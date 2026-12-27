import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2089179) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (lf 141300197695665) (lf 68725718605901)) (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 15301640199) (lf 58827831894059) (lf 58827831894059)) (lf 7896134315035445444742) (lf 9371954918371161194702)) (node (node (lf 7822230220957885309060) (lf 3309873) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661834773) (lf 98967321215016) (lf 33538661834773) (lf 33538661834773)) (lf 5302214727) (lf 6913024071)) (node (node (lf 2214830101) (lf 3490139) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455804051482) (lf 139651399532616) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 1335443) (lf 210015244501054) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 1572997) (lf 125905692565667) (lf 125905692565667)) (lf 6644392003) (lf 139103053766869)) (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 368677) (lf 11274616849) (lf 368677) (lf 368677)) (lf 7969930299079227113608) (lf 123710025212121)) (node (node (lf 7895918115861830975622) (lf 3522875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241058964) (lf 12886376500) (lf 103366241058964) (lf 103366241058964)) (lf 8781650092566125297862) (lf 6913040425)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 131955757547606) (lf 106115557187741) (lf 106115557187741)) (lf 118761685827734) (lf 132507192058063))) (node (node (node (lf 581639) (lf 141304358969537) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 15704563818) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 117111478853827) (lf 9298167940976408625308)) (node (node (lf 1812127763) (lf 3490073) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 15033171985) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 8302034753247350751392)) (node (node (lf 119307817394327) (lf 3342663) (lf 119307817394327) (lf 119307817394327)) (node (lf 1405189058262794264) (lf 117660227125306) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 132505178579145) (lf 8120770601)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (node (lf 9298010295745849426076) (lf 136354475212896) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136903762026697) (lf 925807))) (node (node (node (lf 368645) (lf 9482770506746634698944) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 12080021511) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 92369177608216) (lf 106114751766697) (lf 106114751766697)) (lf 6241787981) (lf 827491)) (node (node (lf 87421711769747) (lf 3227987) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614280857) (lf 15436611686) (lf 136901614280857) (lf 136901614280857)) (lf 102157552558725185994768402) (lf 7584178277)) (node (node (lf 123708011454623) (lf 3506553) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 138554169589866) (lf 12819325087) (lf 12819325087)) (lf 51133398212635) (lf 679987)))) (node (node (node (node (lf 286727) (lf 1794235) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 9445602264933595545760) (lf 53332555767837)) (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 15704342535) (lf 96218878664867) (lf 96218878664867)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 10256524826167014998022) (lf 3473717) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11363464596172608782372) (lf 116559507521576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449862223) (lf 6912794663)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232641372183) (lf 69826572574799))) (node (node (node (lf 1089541) (lf 17249067247) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 14228168788) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 270353) (lf 3178773) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 12482723857) (lf 11879686309) (lf 11879686309)) (lf 972891882211803272) (lf 123710025179345)) (node (node (lf 18143619768329) (lf 3277119) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416508055) (lf 119858847760436) (lf 12416508055) (lf 12416508055)) (lf 62128917192783) (lf 8121016393)) (node (node (lf 4228128799) (lf 3260777) (lf 4228128799) (lf 4228128799)) (node (lf 139100906021045) (lf 123159932829786) (lf 139100906021045) (lf 139100906021045)) (lf 119311441764553) (lf 140203773485287))) (node (node (node (lf 1630343) (lf 141304224751857) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 16644087928) (lf 11745435815) (lf 11745435815)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 82814444134824463330082835) (lf 3244315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 15435874321) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 9445746396616225063072)) (node (node (lf 6789122479188201341064) (lf 3457353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 126456320278586) (lf 16711622837) (lf 16711622837)) (lf 8855378520966094717072) (lf 1925227)) (node (node (lf 14966579351) (lf 3359091) (lf 14966579351) (lf 14966579351)) (node (lf 1432179320012783646) (lf 128658162139236) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 123709622395033) (lf 925777))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 1572871) (lf 101716705222821) (lf 101716705222821)) (lf 98531217785703672605851654) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3227943) (lf 99516071190675) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 109961363914776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 761933) (lf 55531981545509)) (node (node (lf 120407060603027) (lf 3473749) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614182553) (lf 16913006716) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545771540) (lf 8389484645)) (node (node (lf 123708011454617) (lf 3375485) (lf 123708011454617) (lf 123708011454617)) (node (lf 9371810785588751483038) (lf 139654083887216) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 12765561280206010400794) (lf 141303956054201)))) (node (node (node (node (lf 548899) (lf 208915598639164) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 10201636888) (lf 55528894275619) (lf 55528894275619)) (lf 1597507) (lf 68725718556701)) (node (node (lf 1302673) (lf 3195149) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 16643981319) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 53332689952801)) (node (node (lf 118207768879251) (lf 3211577) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608667668) (lf 125355600674856) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 15973802182)) (node (node (lf 12684861595) (lf 3408225) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860085) (lf 136353669906516) (lf 68723570860085) (lf 68723570860085)) (lf 1540278906820018198) (lf 69826438324271))) (node (node (node (lf 565253) (lf 17114718399) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 14630821978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412128323) (lf 139103322218653)) (node (node (lf 1319057) (lf 3162391) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 13422362641) (lf 1433647) (lf 1433647)) (lf 50033081278531) (lf 123710025113761)) (node (node (lf 10330428900450345598996) (lf 3424579) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12349390998) (lf 128654940913716) (lf 12349390998) (lf 12349390998)) (lf 101553901283135817486237712) (lf 7584129097)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472877) (lf 131956025983066) (lf 139101174472877) (lf 139101174472877)) (lf 136904298930391) (lf 140203773452463))) (node (node (node (lf 110512261243017) (lf 141304224686273) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 84672462880915) (lf 3277089) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 16107044881) (lf 16040452263) (lf 16040452263)) (lf 1053962173398221003) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3244363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 138550948364346) (lf 12416524441) (lf 12416524441)) (lf 6107603027) (lf 7181459531)) (node (node (lf 53328528793625) (lf 3506547) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691405471) (lf 139653278580836) (lf 106115691405471) (lf 106115691405471)) (lf 8265118743802991411352) (lf 140753663541456))) (node (node (node (lf 1679505) (lf 3252619) (lf 1679505) (lf 1679505)) (node (lf 828759099802173604) (lf 14227767303) (lf 828759099802173604) (lf 828759099802173604)) (lf 127007083520195) (lf 123710025162911)) (node (node (lf 117110136283283) (lf 3457321) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 123155503644696) (lf 3557187619) (lf 3557187619)) (lf 14832771277) (lf 6778560549)) (node (node (lf 981871590655615122) (lf 3408215) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638710399019) (lf 119860189937736) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237829) (lf 8389484589)) (node (node (lf 8265006124671624741008) (lf 3473789) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691389089) (lf 1810525) (lf 16711876792)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 6644342851) (lf 123709890977997)) (node (node (lf 1433735) (lf 3326221) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 119311039013063) (lf 1585320401457348640)) (node (node (lf 10671546515) (lf 3391803) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 130857387475110)) (node (node (lf 14832378013) (lf 3195235) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810909) (lf 123159664394326) (lf 68723570810909) (lf 68723570810909)) (lf 119311441649815) (lf 132507192090855))) (node (node (node (lf 1613957) (lf 141304359002353) (lf 1613957) (lf 1613957)) (node (lf 25841275035683) (lf 15301910628) (lf 25841275035683) (lf 25841275035683)) (lf 55531042086981) (lf 8265136760400524181660)) (node (node (lf 1543675923) (lf 3293463) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 14362001425) (lf 7449468971) (lf 7449468971)) (lf 12175328513094859710530) (lf 141302345474257)) (node (node (lf 88520954929301) (lf 3342661) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638497305) (lf 139650057355316) (lf 31339638497305) (lf 31339638497305)) (lf 123709085573321) (lf 6778593321)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (node (lf 7084401006900703232156) (lf 125359358771296) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136903762043033) (lf 9372026984762365821102))) (node (node (node (lf 237585) (lf 141303956119745) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 10200743943) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 69825364451415)) (node (node (lf 46732801122323) (lf 3457315) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 16912449553) (lf 132503030849709) (lf 132503030849709)) (lf 5167996997) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288703129) (lf 14362869846) (lf 106115288703129) (lf 106115288703129)) (lf 5839151171) (lf 61030076801067)) (node (node (lf 88521357631641) (lf 3408249) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114341567) (lf 138553901154406) (lf 17114341567) (lf 17114341567)) (lf 9150593986187708924056) (lf 1153054011731607728))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 828759099802157192) (lf 14630469639) (lf 828759099802157192) (lf 828759099802157192)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 117110136348821) (lf 3244331) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 15369535652)) (node (node (lf 2214830107) (lf 3539287) (lf 2214830107) (lf 2214830107)) (node (lf 34638576115739) (lf 128656283091016) (lf 34638576115739) (lf 34638576115739)) (lf 120960776315076) (lf 8389435469)) (node (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (lf 106115557171377) (lf 53332555816989) (lf 2072811))))) (node (node (node (node (node (lf 286725) (lf 2089147) (lf 286725) (lf 286725)) (node (lf 87650737709102135901454371) (lf 3539327) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 141300197630113) (lf 68725718605853)) (node (node (lf 253959) (lf 3514795) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 15301927012) (lf 58827831861283) (lf 58827831861283)) (lf 8486430125394151096454) (lf 8265145767599913156766)) (node (node (lf 1237015) (lf 3375413) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 102265856147496) (lf 33538930286613) (lf 33538930286613)) (lf 7449731147) (lf 6913024039)) (node (node (lf 4093911069) (lf 3539291) (lf 4093911069) (lf 4093911069)) (node (lf 11584834534455803985946) (lf 117661971955796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1761367) (lf 62129856929895))) (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 13422362629) (lf 125906229436579) (lf 125906229436579)) (lf 97322144410151951708749891) (lf 121510733455517)) (node (node (lf 927837191354318982) (lf 3293455) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 499757) (lf 11275477032) (lf 499757) (lf 499757)) (lf 936859236700815496) (lf 123710025212113)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 8121098343)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 136353804124246) (lf 139101174472891) (lf 139101174472891)) (lf 999917878962077846) (lf 132507192058031))) (node (node (node (lf 1122439) (lf 141304358904033) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 16107044869) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 1826911)) (node (node (lf 3422740499) (lf 3522841) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 15033573472) (lf 11879702695) (lf 11879702695)) (lf 129206375243971) (lf 9445746397716005191840)) (node (node (lf 101715631349909) (lf 3375433) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 119859250413626) (lf 12953526453) (lf 12953526453)) (lf 132506252353741) (lf 13282196226605658701896)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (lf 119311307448473) (lf 7584211025))) (node (node (node (lf 630789) (lf 9482770504547611443392) (lf 630789) (lf 630789)) (node (lf 97318121824421) (lf 12080701492) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 98966247473176) (lf 132503030833321) (lf 132503030833321)) (lf 663629) (lf 6778806341)) (node (node (lf 102815008792731) (lf 3375445) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288604825) (lf 15705047146) (lf 106115288604825) (lf 106115288604825)) (lf 1744981) (lf 8389533803)) (node (node (lf 106113677893785) (lf 3539321) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 139653681234026) (lf 17114325179) (lf 17114325179)) (lf 12765570287955625001034) (lf 203416228479026)))) (node (node (node (node (lf 548871) (lf 1144052859522465978) (lf 548871) (lf 548871)) (node (lf 93469629776035) (lf 1187845) (lf 93469629776035) (lf 93469629776035)) (lf 9445602264933595480224) (lf 68725987057741)) (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 4899528773) (lf 9371950412022486253726)) (node (node (lf 10256777031044682629126) (lf 3506485) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363464596172608782356) (lf 117659019165736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100949364644900102929465414) (lf 61029808365639)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 126458065109076) (lf 1548349) (lf 1548349)) (lf 1540282755446358086) (lf 69826572574767))) (node (node (node (lf 73733) (lf 17249067231) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 14362001413) (lf 125906229502117) (lf 125906229502117)) (lf 111063963566275) (lf 139103322218709)) (node (node (lf 401425) (lf 3195157) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 12483436602) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 141302345490649)) (node (node (lf 31338296188951) (lf 3309887) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819161239) (lf 123157382692916) (lf 12819161239) (lf 12819161239)) (lf 53331750395977) (lf 8121016361)) (node (node (lf 6375612447) (lf 3309929) (lf 6375612447) (lf 6375612447)) (node (lf 106115557138605) (lf 125358956118106) (lf 106115557138605) (lf 106115557138605)) (lf 136903762043093) (lf 131407411994831))) (node (node (node (lf 40134926082057) (lf 141304224751841) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 16912449541) (lf 127005338443943) (lf 127005338443943)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 15436226662) (lf 12819226795) (lf 12819226795)) (lf 129207314768067) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3539273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526441) (lf 128655343566906) (lf 12953526441) (lf 12953526441)) (lf 8855446076609906966672) (lf 7449960547)) (node (node (lf 14966841503) (lf 3391859) (lf 14966841503) (lf 14966841503)) (node (lf 1432213954964602910) (lf 131956697071716) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 136904298930329) (lf 141303419363537))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 1572999) (lf 97318121808009) (lf 97318121808009)) (lf 98531217821735768159698950) (lf 123710025195679)) (node (node (lf 117108257235091) (lf 3260711) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855234388183685070992) (lf 116558433779736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 827461)) (node (node (lf 102815008776339) (lf 3490133) (lf 102815008776339) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 17047224446) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1531270608053633044) (lf 7181475917)) (node (node (lf 7084274890716363292816) (lf 3391869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691421873) (lf 138555109113976) (lf 106115691421873) (lf 106115691421873)) (lf 12765570287405265141786) (lf 17181909208)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 11274616837) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 105180088500219139439820828)) (node (node (lf 1433745) (lf 3244301) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 16644104312) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 53332555735073)) (node (node (lf 10671562903) (lf 3227961) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 126455112319016) (lf 103916265447589) (lf 103916265447589)) (lf 16040730831) (lf 15973802150)) (node (node (lf 14832345243) (lf 3440993) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860077) (lf 138552693194836) (lf 68723570860077) (lf 68723570860077)) (lf 1540282755446259734) (lf 69826438291535))) (node (node (node (lf 1122437) (lf 17114587327) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 15033171973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 1450129) (lf 3211543) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 13422960712) (lf 7449485359) (lf 7449485359)) (lf 58829979639883) (lf 123709890961617)) (node (node (lf 10330428896601853558792) (lf 3178821) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 104465954029718) (lf 131953475846196) (lf 104465954029718) (lf 104465954029718)) (lf 114912858317001) (lf 7584129065)) (node (node (lf 4228112407) (lf 3506539) (lf 4228112407) (lf 4228112407)) (node (lf 139101174472861) (lf 136354072559706) (lf 139101174472861) (lf 139101174472861)) (lf 123709622509721) (lf 9372026984762366017742))) (node (node (node (lf 6198790635083801870468) (lf 141304224555201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503515811) (lf 139271) (lf 15503515811) (lf 15503515811)) (lf 7822338331541218279556) (lf 69825498701903)) (node (node (lf 1220629) (lf 3293473) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 1053962173398212802) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3260747) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622825) (lf 139650460008506) (lf 16711622825) (lf 16711622825)) (lf 5704933443) (lf 7181459499)) (node (node (lf 53328528777241) (lf 3539315) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200686117051) (lf 128658296356966) (lf 140200686117051) (lf 140200686117051)) (lf 9150593986187843240088) (lf 140753663541424))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 792726454291169416) (lf 14228185172) (lf 792726454291169416) (lf 792726454291169416)) (lf 118211393167559) (lf 140202833862863)) (node (node (lf 99516339658901) (lf 3506473) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 125354526933016) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 1876164)) (node (node (lf 981886983952629915) (lf 3424599) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638710399003) (lf 123158724870216) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237781) (lf 8389533797)) (node (node (lf 1335331) (lf 3506557) (lf 1335331) (lf 1335331)) (lf 141300197744825) (lf 53332555817045) (lf 140754200232120)))) (node (node (node (node (lf 1204359) (lf 69826438225983) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 12482723845) (lf 99517145063587) (lf 99517145063587)) (lf 5033746499) (lf 139103322218715)) (node (node (lf 1695879) (lf 3162383) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 17046757502) (lf 3020251173) (lf 3020251173)) (lf 114912455614601) (lf 12986944728738600452128)) (node (node (lf 118208171532435) (lf 3440955) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442524836) (lf 138549740404776) (lf 103366442524836) (lf 103366442524836)) (lf 14966972615) (lf 7584145509)) (node (node (lf 12684861589) (lf 3228003) (lf 12684861589) (lf 12684861589)) (node (lf 11658617006051033448476) (lf 125358687682646) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 122609976533143) (lf 132507192090831))) (node (node (node (lf 73735) (lf 141304359002305) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 1812111379) (lf 3375385) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 14362484822) (lf 4228243495) (lf 4228243495)) (lf 113813212455107) (lf 123709890896033)) (node (node (lf 101715094462613) (lf 3162439) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279119913) (lf 12886425658) (lf 66524279119913) (lf 66524279119913)) (lf 132505178595529) (lf 8121098313)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (node (lf 9298023808194401697964) (lf 126458870415456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123709622493385) (lf 9372026984762097385646))) (node (node (node (lf 368657) (lf 141303419248833) (lf 368657) (lf 368657)) (node (lf 3825541159) (lf 10201653272) (lf 3825541159) (lf 3825541159)) (lf 43435608825923) (lf 52232909938719)) (node (node (lf 29139004497941) (lf 3522851) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 16912621692) (lf 106114751783081) (lf 106114751783081)) (lf 6241755211) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184565) (lf 14631305306) (lf 136902151184565) (lf 136902151184565)) (lf 5839151123) (lf 58830516477995)) (node (node (lf 106113677910173) (lf 3424633) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117039) (lf 139653412798566) (lf 140200686117039) (lf 140200686117039)) (lf 1794139) (lf 140753663295664))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 14630838362) (lf 32438613270563) (lf 32438613270563)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538930286643) (lf 136349643374616) (lf 33538930286643) (lf 33538930286643)) (lf 5436465223) (lf 15369535652)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 34638576050203) (lf 131954818023496) (lf 34638576050203) (lf 34638576050203)) (lf 120960776315028) (lf 8389435437)) (node (node (lf 2886000675) (lf 3408255) (lf 2886000675) (lf 2886000675)) (lf 106115557171361) (lf 51133398294605) (lf 2072795))))) (node (node (node (node (node (lf 548869) (lf 1925339) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 57349) (lf 11208532131) (lf 11208532131)) (lf 7121298999747529801888) (lf 53332555767885)) (node (node (lf 385031) (lf 3547567) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 15435874311) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466157489704943750) (lf 9371954918371161194654)) (node (node (lf 47830433718291) (lf 3391797) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661720085) (lf 12886278184) (lf 33538661720085) (lf 33538661720085)) (lf 6375989319) (lf 7449927751)) (node (node (lf 6241394717) (lf 3178845) (lf 6241394717) (lf 6241394717)) (node (lf 11584825526706189451290) (lf 119860995244116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232641470535) (lf 69826572574827))) (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 13422862408) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 12080021521) (lf 11879686315) (lf 11879686315)) (lf 972888033719779464) (lf 141302345490653)) (node (node (lf 18143619768341) (lf 3162431) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819308711) (lf 116560312827956) (lf 12819308711) (lf 12819308711)) (lf 53331750412361) (lf 7584145481)) (node (node (lf 2214846491) (lf 3457383) (lf 2214846491) (lf 2214846491)) (node (lf 103916399665325) (lf 138552827412566) (lf 103916399665325) (lf 103916399665325)) (lf 122060220711062) (lf 140203907735759))) (node (node (node (lf 1237127) (lf 141304358904001) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 16107217008) (lf 11342766243) (lf 11342766243)) (lf 117111747289283) (lf 53332690034775)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 9445746397716005126304)) (node (node (lf 119307817394325) (lf 3408201) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416622761) (lf 123157785346106) (lf 12416622761) (lf 12416622761)) (lf 132506252353737) (lf 13282160192310947151912)) (node (node (lf 14966579355) (lf 3342703) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705583) (lf 139653010145376) (lf 69823216705583) (lf 69823216705583)) (lf 136903762026649) (lf 7584211025))) (node (node (node (lf 368669) (lf 9482761497348356702400) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 12482723847) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 123710025195735)) (node (node (lf 83418980732527781374738436) (lf 3162407) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 102264782405656) (lf 132504104607917) (lf 132504104607917)) (lf 6241755205) (lf 6778806309)) (node (node (lf 120407194837147) (lf 3391829) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184553) (lf 16107700336) (lf 136902151184553) (lf 136902151184553)) (lf 51132995624981) (lf 7584178253)) (node (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 136355548954736) (lf 17114325167) (lf 17114325167)) (lf 12765570287955625000986) (lf 2039929)))) (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1187973) (lf 1351717) (lf 1351717)) (lf 9445602264933327044768) (lf 68725987057693)) (node (node (lf 647215) (lf 3326217) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 16107044871) (lf 102816082649251) (lf 102816082649251)) (lf 5436416071) (lf 1843297)) (node (node (lf 87421443301523) (lf 3522869) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363446580124630417428) (lf 119858042454056) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448523) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (node (lf 33539064504365) (lf 128657088397396) (lf 33539064504365) (lf 33539064504365)) (lf 12617996332616565440534) (lf 69826438324327))) (node (node (node (lf 172037) (lf 17249067199) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 14362386518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 123709890928797)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 1572881) (lf 12684992677) (lf 12684992677)) (lf 50032947060803) (lf 123710025179297)) (node (node (lf 31338296188949) (lf 3350935) (lf 31338296188949) (lf 31338296188949)) (node (lf 12752191654) (lf 125356405981236) (lf 12752191654) (lf 12752191654)) (lf 62128917192781) (lf 6912811049)) (node (node (lf 2080595991) (lf 3391851) (lf 2080595991) (lf 2080595991)) (node (lf 106115557138589) (lf 126458467762266) (lf 106115557138589) (lf 106115557138589)) (lf 119311441764505) (lf 131407411994799))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751809) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503532199) (lf 16912523388) (lf 15503532199) (lf 15503532199)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 15704342545) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3162443) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526425) (lf 131953878499386) (lf 12953526425) (lf 12953526425)) (lf 8855446076609772716176) (lf 7449960523)) (node (node (lf 8191210140627843104918) (lf 3424627) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 136354743648356) (lf 12953575611) (lf 12953575611)) (lf 136903761928345) (lf 141303419363505))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 13422362631) (lf 101716705222793) (lf 101716705222793)) (lf 113812943986883) (lf 123710025162959)) (node (node (lf 99516339626131) (lf 3408169) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 117657945423896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980293) (lf 827429)) (node (node (lf 120407194820755) (lf 3539285) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (lf 12544200348022960848916) (lf 7181475885)) (node (node (lf 8264866511433774596240) (lf 3416479) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691421857) (lf 139654620758136) (lf 106115691421857) (lf 106115691421857)) (lf 14967087323) (lf 17181909176)))) (node (node (node (node (lf 1204357) (lf 16980353213) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 105181121517887267174711324)) (node (node (lf 1695889) (lf 3260685) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 16912449543) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614661) (lf 1585320401457348688)) (node (node (lf 118208171548823) (lf 3277113) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 128654135607336) (lf 103916265447573) (lf 103916265447573)) (lf 13893198023) (lf 15503769766)) (node (node (lf 10805813397) (lf 3490145) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860061) (lf 139652204838996) (lf 68723570860061) (lf 68723570860061)) (lf 12617996332616565440534) (lf 69826438291503))) (node (node (node (lf 1220741) (lf 1153061708313116862) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 15033475168) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 1712273) (lf 3227927) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 14227767313) (lf 3154468903) (lf 3154468903)) (lf 58829979607107) (lf 141302345474265)) (node (node (lf 10330428900450345598984) (lf 3195205) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12752044182) (lf 136351522422836) (lf 12752044182) (lf 12752044182)) (lf 123709085573325) (lf 8121000009)) (node (node (lf 6375596055) (lf 3195245) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971885) (lf 138553095848026) (lf 139100905971885) (lf 139100905971885)) (lf 136903762043081) (lf 9372026984762366017710))) (node (node (node (lf 7379382255801213173892) (lf 141303956250849) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 1187847) (lf 15503581351) (lf 15503581351)) (lf 8412634141899923931268) (lf 69825498701855)) (node (node (lf 29138736029715) (lf 3359011) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 16643981329) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 6913024067)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 13423345736) (lf 16711622809) (lf 16711622809)) (lf 5704933395) (lf 7181262891)) (node (node (lf 10625473221738958618640) (lf 3252619) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12953575599) (lf 131956831289446) (lf 12953575599) (lf 12953575599)) (lf 9150562459341049888920) (lf 132507124760752))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (node (lf 828755251310133384) (lf 14362001415) (lf 828755251310133384) (lf 828755251310133384)) (lf 127007486189767) (lf 140202833862815)) (node (node (lf 117108525703317) (lf 3162411) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 126454038577176) (lf 3959840803) (lf 3959840803)) (lf 990906280989769924) (lf 1876132)) (node (node (lf 981886983818403986) (lf 3473751) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064487963) (lf 125357748158536) (lf 33539064487963) (lf 33539064487963)) (lf 119311307415701) (lf 8389533773)) (node (node (lf 2617548835) (lf 3539325) (lf 2617548835) (lf 2617548835)) (lf 106115691323553) (lf 53332555817037) (lf 140754200232120)))) (node (node (node (node (lf 1335431) (lf 210015244632158) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 12483338298) (lf 125905424130211) (lf 125905424130211)) (lf 5570617411) (lf 123709890977949)) (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 368683) (lf 10200743953) (lf 368683) (lf 368683)) (lf 119311039013061) (lf 1585320401457250336)) (node (node (lf 14429642899) (lf 3473723) (lf 14429642899) (lf 14429642899)) (node (lf 103366442524820) (lf 139649252048936) (lf 103366442524820) (lf 103366442524820)) (lf 16040714439) (lf 8121016421)) (node (node (lf 14832345237) (lf 3260771) (lf 14832345237) (lf 14832345237)) (node (lf 106115557187765) (lf 126458199326806) (lf 106115557187765) (lf 106115557187765)) (lf 122060287959238) (lf 132507192090799))) (node (node (node (lf 188423) (lf 141304358969585) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 97926681115943859833552900) (lf 9298167940976811278492)) (node (node (lf 3422724115) (lf 3408153) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 14630469649) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 123709622460577)) (node (node (lf 119307280507029) (lf 3211591) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524279119897) (lf 109963645616186) (lf 66524279119897) (lf 66524279119897)) (lf 132506252353743) (lf 8121098281)) (node (node (lf 12819112095) (lf 3162479) (lf 12819112095) (lf 12819112095)) (node (lf 9298023808194401697948) (lf 128657893703776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904298930389) (lf 9372022478413690945710))) (node (node (node (lf 630801) (lf 9482770506747171700960) (lf 630801) (lf 630801)) (node (lf 3825541157) (lf 11274616839) (lf 3825541157) (lf 3825541157)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 46731190542357) (lf 3178789) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 17046683665) (lf 132503030849705) (lf 132503030849705)) (lf 630859) (lf 106993846205060452603936802)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973658265) (lf 15033958496) (lf 101716973658265) (lf 101716973658265)) (lf 6107586627) (lf 13355938164155175485482)) (node (node (lf 106113677910169) (lf 3449251) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117023) (lf 131957099724906) (lf 140200686117023) (lf 140200686117023)) (lf 52233044189211) (lf 811091))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 15033171975) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 140202699579599)) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579221) (lf 138548666662936) (lf 31339638579221) (lf 31339638579221)) (lf 6376005711) (lf 1892455)) (node (node (lf 4093878299) (lf 3391835) (lf 4093878299) (lf 4093878299)) (node (lf 32439015923739) (lf 136352864600136) (lf 32439015923739) (lf 32439015923739)) (lf 118761551593620) (lf 13429788193594113032236)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (lf 106115557105825) (lf 68725718605909) (lf 2072763))))) (node (node (node (node (node (lf 155655) (lf 1925307) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 1105925) (lf 11476967587) (lf 11476967587)) (lf 9445602264933595545776) (lf 68725987057749)) (node (node (lf 647175) (lf 3383707) (lf 647175) (lf 647175)) (node (lf 10994736874783114616866) (lf 15436144742) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (node (lf 93089501971846011145191444) (lf 109962437656616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449731143) (lf 7449927719)) (node (node (lf 4093878293) (lf 3195229) (lf 4093878293) (lf 4093878293)) (node (lf 11584834533905444192282) (lf 123159530176596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470487) (lf 69826572574823))) (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 14227767301) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 139273) (lf 3490067) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 972891882211819656) (lf 123710025212065)) (node (node (lf 31337759301653) (lf 3211583) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819308695) (lf 117659824472116) (lf 12819308695) (lf 12819308695)) (lf 62127843434569) (lf 7584145449)) (node (node (lf 2214846487) (lf 3178857) (lf 2214846487) (lf 2214846487)) (node (lf 103916399665309) (lf 139652339056726) (lf 103916399665309) (lf 103916399665309)) (lf 123709622509781) (lf 140203907735727))) (node (node (node (lf 1368199) (lf 141304358772929) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 16643981317) (lf 127004935774371) (lf 127004935774371)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 9445746397715736690848)) (node (node (lf 119309428007061) (lf 3424585) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 125356808634426) (lf 12416622745) (lf 12416622745)) (lf 8265082710607389065360) (lf 13282196226605524254760)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705567) (lf 126459138850916) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930377) (lf 7584210993))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 12483354682) (lf 92919941079177) (lf 92919941079177)) (lf 98530627489893313900199942) (lf 123710025195727)) (node (node (lf 86321931657363) (lf 3211559) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607913) (lf 12886147096) (lf 132504104607913) (lf 132504104607913)) (lf 630853) (lf 6778806309)) (node (node (lf 102814874558611) (lf 3424597) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184537) (lf 16644571256) (lf 136902151184537) (lf 136902151184537)) (lf 1531274456545771588) (lf 7584178221)) (node (node (lf 123708011454621) (lf 3219847) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 138554572243056) (lf 17114325151) (lf 17114325151)) (lf 12765570287955624935450) (lf 25233924152)))) (node (node (node (node (lf 548883) (lf 8389369917) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 10200743941) (lf 29139809902627) (lf 29139809902627)) (lf 9445602263833815416992) (lf 68725718556749)) (node (node (lf 9961593105864873607174) (lf 3178765) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 16107233392) (lf 129205167055019) (lf 129205167055019)) (lf 5436416069) (lf 53332690051105)) (node (node (lf 10268893331) (lf 3178809) (lf 10268893331) (lf 10268893331)) (node (lf 11363464594523139899412) (lf 123156577386536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 131407143297191)) (node (node (lf 10537361557) (lf 3375457) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504349) (lf 131955623329876) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358038) (lf 69826438324303))) (node (node (node (lf 303109) (lf 17114718431) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 14630469637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 1187977) (lf 3277077) (lf 1187977) (lf 1187977)) (node (lf 846773498580123812) (lf 1573009) (lf 846773498580123812) (lf 846773498580123812)) (lf 58829979623499) (lf 141302345490641)) (node (node (lf 10330320810210796666888) (lf 3547567) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12752191638) (lf 126455917625396) (lf 12752191638) (lf 12752191638)) (lf 62128917192777) (lf 8121098341)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472885) (lf 128657491050586) (lf 139101174472885) (lf 139101174472885)) (lf 123709622509769) (lf 140203773452495))) (node (node (node (lf 79791760605864921497911300) (lf 141304224686305) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419427) (lf 17046683653) (lf 11745419427) (lf 11745419427)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 15704662122) (lf 12819226791) (lf 12819226791)) (lf 1053955576194228418) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3195211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711688377) (lf 136351925076026) (lf 16711688377) (lf 16711688377)) (lf 5839167571) (lf 7449960491)) (node (node (lf 1318945) (lf 3473779) (lf 1318945) (lf 1318945)) (node (lf 106115691405487) (lf 138553766936676) (lf 106115691405487) (lf 106115691405487)) (lf 9150593986187843240136) (lf 132507191877809))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 13422878792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 140202833862871)) (node (node (lf 117108525670547) (lf 3424553) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 119856968712216) (lf 3959857203) (lf 3959857203)) (lf 14027432133) (lf 6778560549)) (node (node (lf 837756402579759250) (lf 3359063) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638710399027) (lf 117661166649416) (lf 34638710399027) (lf 34638710399027)) (lf 1531274456545656852) (lf 8389484621)) (node (node (lf 8265006124671624773776) (lf 3441021) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744829) (lf 139654889193596) (lf 141300197744829) (lf 141300197744829)) (lf 999920078253801626) (lf 140754200232120)))) (node (node (node (node (lf 1335429) (lf 140754468700348) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5570601027) (lf 123709890978005)) (node (node (lf 1302663) (lf 3293453) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 16912539772) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119310502125765) (lf 12986944728738600452128)) (node (node (lf 14429659287) (lf 3359035) (lf 14429659287) (lf 14429659287)) (node (lf 101716973625493) (lf 131952670539816) (lf 101716973625493) (lf 101716973625493)) (lf 14966972619) (lf 130857387475110)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810925) (lf 119861129461846) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881943) (lf 110620845065368920025317422))) (node (node (node (lf 1351813) (lf 141304359002361) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 9298167940976811344076)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 14228267092) (lf 4228243499) (lf 4228243499)) (lf 12175256455500821782594) (lf 123709890961569)) (node (node (lf 10330428900450345582600) (lf 3227973) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (lf 132505178595533) (lf 8120999977)) (node (node (lf 6375858207) (lf 3244397) (lf 6375858207) (lf 6375858207)) (node (lf 139100905971869) (lf 139652607492186) (lf 139100905971869) (lf 139100905971869)) (lf 119311441666201) (lf 8855513644349823500462))) (node (node (node (lf 7379454313395251101828) (lf 141303956250817) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 1187975) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412670172895966150788) (lf 52232909938767)) (node (node (lf 46730922074131) (lf 3424547) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124826914795126800) (lf 16644186232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436448843) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3457359) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288703145) (lf 14228652116) (lf 106115288703145) (lf 106115288703145)) (lf 6107619411) (lf 61030076801099)) (node (node (lf 10625756950164884652048) (lf 3375481) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575583) (lf 136354877866086) (lf 12953575583) (lf 12953575583)) (lf 9150593986187843141784) (lf 1153054011731607728))) (node (node (node (lf 1679517) (lf 3293443) (lf 1679517) (lf 1679517)) (node (lf 828759099802173576) (lf 14362402902) (lf 828759099802173576) (lf 828759099802173576)) (lf 127008023060679) (lf 122610245099727)) (node (node (lf 117110136316053) (lf 3195179) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 128653061865496) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 15369535652)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 126457259802696) (lf 33539064422427) (lf 33539064422427)) (lf 121510330671253) (lf 8389533741)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (lf 141300197744817) (lf 68725987057755) (lf 2089213)))) (node (node (node (node (lf 1597575) (lf 210015244632126) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 1572869) (lf 99517413499043) (lf 99517413499043)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 401453) (lf 10201735192) (lf 401453) (lf 401453)) (lf 972891882211819716) (lf 1585320401323032608)) (node (node (lf 14429708439) (lf 3506491) (lf 14429708439) (lf 14429708439)) (node (lf 101167217803412) (lf 102266661453876) (lf 101167217803412) (lf 101167217803412)) (lf 16040845519) (lf 6913040457)) (node (node (lf 14832607389) (lf 3309923) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187757) (lf 128657222615126) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959190) (lf 140203907735783))) (node (node (node (lf 319495) (lf 141304358969569) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 15704342533) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 112713432342723) (lf 9298154428528259072156)) (node (node (lf 5570207763) (lf 3424537) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 14630920282) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 9445746397716005191888)) (node (node (lf 88520954929289) (lf 3227975) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524279021593) (lf 116560715481146) (lf 66524279021593) (lf 66524279021593)) (lf 123709085556937) (lf 7583899689)) (node (node (lf 14966595743) (lf 3211631) (lf 14966595743) (lf 14966595743)) (node (lf 9298023808194401632412) (lf 131956428636256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 123709622493337) (lf 1974385))) (node (node (node (lf 237573) (lf 9482770506747171569856) (lf 237573) (lf 237573)) (node (lf 2751766537) (lf 11275395112) (lf 2751766537) (lf 2751766537)) (lf 47834058006599) (lf 69825364451359)) (node (node (lf 46732801155093) (lf 3195173) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 17046839422) (lf 132504104607919) (lf 132504104607919)) (lf 5436448837) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3162451) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136901614280873) (lf 15302393956) (lf 136901614280873) (lf 136901614280873)) (lf 6107586579) (lf 130857655943338)) (node (node (lf 123705863954585) (lf 3473785) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 136355146301546) (lf 12819325103) (lf 12819325103)) (lf 51133398278171) (lf 811059))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 32438747488291) (lf 15033491552) (lf 32438747488291) (lf 32438747488291)) (lf 127008023109831) (lf 140202699579551)) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661834789) (lf 139648178307096) (lf 33538661834789) (lf 33538661834789)) (lf 7449747535) (lf 7449927779)) (node (node (lf 6241361947) (lf 3440987) (lf 6241361947) (lf 6241361947)) (node (lf 11584834534455804051498) (lf 138551887888456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 120960574849172) (lf 13429734147099646853164)) (node (node (lf 6644097059) (lf 3473791) (lf 6644097059) (lf 6644097059)) (lf 141300197728433) (lf 51133398294557) (lf 2089195))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b4081805f0002281408588b1116622d4434886d10e2233447f88c7113e05743e3815e996f16ac3f8490d86a632d23e3c06100be2824017802d005624345098cb71476287c0eb8ca3149e19246608a1705de0c344818905110e21f44fb88ed104e09843e382b305ad33066518a4f1416281c504802f005628146238cad04aa0f5c05184f708fe023c2d085ab144e313c4b18965110e21f44fb88ed104e0acc1304cb79426048c0308a09005e00b401586fd1976293c65b8a330c92287c6608a1705de0c344818905110e21f44fb88ed104e09843c3879505ad33061a78a070052311c65682cf04ae0084102831b063e0eb41f780fd197f16ac3f74cb7805e00b42d88cbd142e0bbc1868903110e27dc65b87ea997b0d243f84cbb943e328e1a78ca2921b0d4c4868cb9947632d61268330921b017c504802f005a281465a8a4f143e075c3248cb9142e0bbc1868903110e27dc4138793121932e65058a07141228146238cad04920f5c05184f7011e1e5441389f7110e258c6278a27187a16ac28d85a0989f00c40168c4e996f215440f8787148532d61a98a1f196721043f64cb18c862082657c35b0fd9329e2da87ea992b28ac09581ad0206017c0008a05021622cc45a886d10e2231c44f815d194e325451d4ca18c92208264acc951942284a656c343065d3286650888713ee1cf43a08a43144611dc38885a50f021e7c3218827149d32561268c85142e0bbc64a4cab8b4e19bc2cf4c95805e00b41268c94994f329c654c72b1425329e50f834b11ce32965278ca387b20cba650ca0b140e00c401689630e7a1cac3a08a431476288c23b8c4d0e22289c3d187a10ad615440518a2f193f19ec2d248e7941228143f389d7110e27dc410881f0a12243243ac8e5146d090611486f4847f0b9c2074003825606b4081824110ea284c11b805f0006000450283c3057608fc473886d118e05741bc837306660d4c523802f190a285c648830890eb040c1208a13046e327c08181ad025609045098ca1046e017c5048001140a321419a8a1705de286c0ae887507c6231c27b8a4f10da22743f3808f13ae0af464b4ca1825609045098237020600bc0168c95990a325264fca4706a60cc2486c795011d2216442890c993b0b9c13b4c9b8b62311264ccc8f12c9325e44389f7103d325650b8c93861a32464828c8f90fa32364ec87e699170ec403d4c898a8a321e42d87da990b0d141984c838ad63206441896a98ff21343f74c7d8ad631ee1868c7992d631de4cb890a98eb27b44b24c7386be1fc2638c81f18c7275c62dc9f913ed2396114831a8caf1dcc51b42858bee2042120c12b035a040c1428241148e08dc32b8330848308dc39e872b148628ec38987810f3e293c47282410576314640f88e993ee221c4eb87e6848328240018a05011e090444f89d511d123963958a3b0e7a290c11b87130f3e293c3a08a230e2a11d45058a070f46028c2c181cf02aa017c504800300022814046866104822394473886910da2334463815f0bb6155c63183c3039a075c3468680850b0a1411b812b035a040c02f8a09000228145158c5b148e042c62388b3116a285c4368871118e227c0ae82ef0e12240c443891718a2023c15d837f0722292c50f8c6f909a31b61a787ec98a308dc62d8c51148d316e3958c5b147531ae3848a1698d30dfc633c887122d21d643a833498a313dc50f8a0b140e0d3c19983d707aa028a43aca0b140e0f841ef80a28e130bbc383c02f005a0c32381c34f0fdd195e1a78a1e86ef288c183c47718990ad622784a8850b08dc09581ad020600bc01682b5050a0dec1be83770cae1c0c393872d0e0e1cac3848a431446291c6238a17060e240c443896f139227dc43a8a2b18a2161c3f14c518b16209c2a78a4f144e3194475c5c10fd521d62da881f0fd620f45274657835a0ad4142837706fa0dec11b812b0206017c504802f005a000c0008a051476090447388e911d621b44388875118e227c45b815f011e042c32b855718c6291c6238a17060e240c443896f18a131964208a1e98c71cf452187130e2a1e043cf8459149e162c4138c6192e627744fe4c5f86b6317642b87ec98b71d045118c5988ee1c5262bc89f127f275449f4c558da61f8a629c343189131462c584590e29313e2a8856a989b16a42d04c4b8f3e1f62617cc2f120931261d7840e988f0d241984c4590aa1faa142c06100be000c000815d050a232c47dc9c111f5310e1778391061131063ba877700d530fe1d5807a987b16ac2cf4c3b882a136425b843b187325344f28932986714746194c378f6214740514c3585a61e840514c3385a6028a618c6cd0eb930be4f689d8985b2bc406f8b2a934b271c4d24c2b81a615a2614c4370acd309e611896e984b03642b44c23910e258a610c88712de162a60fc23706691896312807a983b16dc2d04c1b913a3066035886d1121305e4338012982b004c035886713ca223a609c9e510cd304628d859b0d11303e23b859c981b10dc5b94c0b8026023c43589e71139302644e808e980f1dcc5df4c0590fe27ba601c249014602bc0588a9f18030d440a84bff822e16825fec24d0e292fee10686f897f3113c37c4bf7889e1bca5facb2f0e462cca5f9cb8b0e462e3a5f8cbf1179a2f5c38d8be497e32fc45e3872317952fc638e872f17a9) (ReplayFast.packedGroup 6 0x286c48b8a17195a0f0c43689f7110e240c4b18656922f00bc17783911886240c44389171a820e024a2ca2b128a04ac69a8c6b0b6216ac2da8a33144e288c50f8031005a213442b8a4b1486181c6914cd792ca27b44c84c6b866e1fc24a2ca2b020634ec2d885ab1466289c4a283c3143e335c4b5888312160d3c6978cdf18d6286a66bc031005a351265dc7e10ad525164a28cbb149d25162d88a330b56289c2da8a23006200b40158d4719d615bc4b18965110e21f44fb89451042190c3488cd70925351e018802d0056351a69dcd3b0e06287a6a3c137117a21f44b28d458ade33ae30385f319d6292a6a1c425090535061e1832e9a7f23bc50f4d3d8f26207269dca2b020600c4016802b143e216442688571466292c52188ef0b5616d45138a230c0e14bc2b7896510fa25144c884930d2a190c66bc4590b4923be1a787f0800b277447740038006040c0028cd7148d349e03d84510df1335e50f8cd71a4e0cdc19f833d1426285c5058a07195a32141ea83d7049a028c51d8d338e521c8c43a8a2314860fac29d87da99af349c19b833f067a284c6028a1698cb0f646564c05995a32141f7824d10ea28ea002c103000a0f0c66b4871980a241a002c0050006040c4388d33149e319469a4d398c0e34846744d37980a259a699c103000600144388d331a6b0cdc3f64d3390e20cdc50f8859109a215c5198a4b1486193c41089f7110e263c34e86990a5e181c5118cf9144d34c63b48a3690e300ac01681371176221c4fb887119ce285c41188bd10fa24140178a1f069e34bc50d8375061934be1e6832e9a5709343894871943e21644208a33149e21b63278820800b000c0d6810300be00045028a2b021622cc45a886d10e2231c44f815f000a34ac5058a0714122814693833f067a284c50b8a1f190a09341248cad14760f641eb8a4f014613dc0478795103e27dc4438963189e289c3948a2308e63132696c493144534ae1e18d2b066e0cba695c00100be06b4502810b116621b4463815d06e60f0c00181031046285c6568a1e9a5311dc38848758e3a21d2693c02d0056342a486c24d1909001602f81ad0002281408588b310da231c0af815d0006040c523800507860dcc66f8a1710460cdc19c8a13143e243451d87ed10b2213442088571466292c5278a430c9217dc3c386991a3f2074652cc5b131d208e017802d005604dc18880639a2222f2002ca4700be06b40008a05021622cc43688c702be057445a8871113e253c5158003020600c40168d1f066e208c50f87ef0b6216ac5198a270be615442b7896312ca221c43e897b13ee264465280631412001450286490bc61a5c27c808f09721e444134d25859e028a691c56f0a5e259c34f887f90fe264a411ca09140a287c42c884d1082215c5198a4b149e290c32485f70d32263c44389f710461e243c5808e9a4325ac408888313e5308e61189f69a3f00c4016802b026e22f445f887d10fe24144b289930e12285c66f8d1f1a3a16c42d58a33144e17cc2b74d1f943e0f6442c884d149e28cc52586490bee1a6268ec3490fdd344e46088831a25346e3298d198d3a345e27f881c9a2b0d6c3f74d1393c21f9a688c9ed1209343e332859e9a1b15143ed4d0b8fce04dc684c9e11a0f265c4604d0588ee168a681c78d0e193406225857899f721fc4ed48c593ca2312284c8210a12207a675c7fb145d338e047815f113a0dbe4f388c6800706b4081812b0006287c0e78ceb14660dbc1e183d9149e193c6718a47069e31bc525882113ee221c48189630fda195e1a783cd1436215c1f78a43005e310c6748a17144e0c6c32b8a130e7e288c67cc5c10fe1195e114865699eb21343f64ce38c9e33fa649c449124f12ec215436f943e0dbc66a8a4686df287c519836f0fce275c44389f700be00046498a1b02ba231c43689271006293c3278821103a0afc1e44c9399f2292a1b7c36f19e6285c671883b805e00b4649436f80be2824017802d0002281441d88510fce293c52189d713b2193c443887d13ee2414410881d057e1e24047889d195a21b450b88c7061a0c441b7815c99d7287c0e7805f1412000434681d7119a21a4462815d02be33d41ec8a4f0cb23404523885919f6292c0178ceb19ce310c50b4cfb90b200bc0168cfb142e0bbc675830c9a030f6452783c319ff1f9c631882099f7214c5058a0707aa0f5c05183af0686103c18d83310552081413182eb04ae14f461a87d099eb287c017802d19ea291c1a7885919be102450b838b19d60c4267accf519f6292a67ec58b0a0e207267dca1f19f300bc6568a171922310a67bc789103933d650f802f005a214c6798a1705de324a679c3af06861022678c2e7081933be1308a1299db0d4c1974ceb9216220c4b58ce9144e16f43f54ce9806200b46704ce385de338a673c3490fd93396228807a99c71ff450d4ce18a9e15aa66fc349065d337644088f099b71f8c48189f9139133663cf87d2999311142bc400380060f0c0818cc919af287c66ac34f065d334e303856e99a30d943f64ccf9206333644389f71039332e10382949993000c1e1812b035a040c02f802f005a00045028a47143e042c65688b3142e21b4463815d06f2324a663c7e7102233164ec8cc393da27aa660c87d13d6204264ac5b10f8f21643f540039456325452380030256)) (q (ReplayFast.packedGroup 6 0x1aa6cbc0b501661cbc6cb4da5816a02cc3ed4da38ec22b4a6d0c3cd0809331666287e69b3f153c6cec0df0ad1305e19e87e690d321a460b4d9b88c2162a6ccc38b081e2aba6cbc7db15a536561ec840c9b27037c1854d91811e1e5c451898d1385363e13e82830bca178c0ab815b096a12bc60a4c1d822e30726c6c9e512990ef621384ed08ad0eee1de80750775362e1028329063d362636586cd17ae1e645ef4d878a861f6a6c2c34b1b07093413b4c8b8766322a6c0c4ef0de535fe3d182510e2535f61a5832c9af7079c31886c29af31cfc3938b7d08ee2f5a6abc47f1aad35de27984529aeb11f438885a50f461e8408f80a29ae72ee42d88b9a9ae335bc5b985b116dd35be2da85c7173135b627984569ad7354c6b58b070e662dd26b5c73f0e622c426b4c7a30fb1359e05880b515762b0c2d886c69acb1e7c5654d5f97021ce45e84d539aa62f2a6aec339009604da6a9cb7b0e722c5a6a5cd4b16ee1ce45894d4b8e3e1c845834d478fee1fec5f68c358c922eca503c59f09321692313c1bb038e102a312c6270c490dde1b181e902a100a600180291426357c0818a1f000600a450983770676285c5058a07195a0f541eb8c35014534fe2e486c699730ebc18e4c359416281c39e872b148628ec61a8c0388ea1c421bbc00306ee28ac0148a131806242c441896b19d2289c3a08d531445300e65c8a17143e00046018a0e9973000c0148a131abe00a450983771456000c69f8d4b144d32c63cf871086ef000c0148a131abe00a4509800306ee285c19d8cb886ef000450785b706ee289c50f81031416281c6328cad07ae0f5452783c31a8e028c4b18473110e168c4fb8cb086ef00a4509800302060dda601c34d180535662d685a09aab1e7c3e84d539aa6000a6a2c66d0d7d34fe0018001141e170c07b8d3e9973000450785b70052284c001810306ee1cf43958a27148628ec23b87e70e2227643d1887d12ca351a014cd65000600a451181031971323e1738406805335645158001141e00a42e18a2719d2040c6b285c91466287c4b1888713ee323a014cd59145635940008a0f00a2040c0a88029144e33a44b1888713ee287c0f481031466287c647cd45065d300e0818709191d00a60008a0f020601446b2814f01d6281c0148c03094a11046ae80269807000c0008a0f00a2040c6b28151143e07745038d6714761c8c6aa8a430a1e0b9c60182769acf282c50384750146092c13b82c70e2535660008a0f00a2040c5058a070b6e35940a885a10b3e11cc0df80a31ab2287a6b2c00106a2283a6b1c7db058e1f426b0c21d0de9357e3a08a229abb09141984949938e252265cc7291971356e33684730b4535661ea8c030665355e3d087109aab1c74254844f146d354e39b8bf7146d354632286989a9f11243794d4d84461bd2698cd31147d352e3f38ce91a9331d44ec4d479416281c6278a2f0b42167c33d851b014534fe39b8a37089e15f2699c3550fdd33be1b087ee9253316c4f449178b721fc2001ca4700060004507869186aa1fb2001ca470006245c4948001141e287c426884110ae1a42001c003148d323e6978a1a980b08dc198492980020d5450749058c9e21b4478cc610b15239e4ee89729183309c2c5488193f225ba348ca4b149e290c32786910fe121d6611881c8d2317142e68a27144633a4303852f12ce21fc34a40039456000450785b91a7d00060818003148e000419f833d1426285c50f83371416281c6428cad049209341eb80a314763014699405f811e0f2445089c1125100060008003148e041c0818a1f00be293c3f383d9195a285c017802d005627644ef89e110fa2204441890511e2230418881370716073c1978335069608dc509826105aa1cf4348840a80bf287c016802b0fce27644f0887d110624144b288c119d204dc513805f142e1c2450d8d2f0696284c39b8741146e2fdc511405f8fce277c44088f113ae221c4fb8a1f00be2824017802b140a32b41a183c30662208440f886d046e19840eb88cd10d2226c473808f14760acc1268cee8d23211452140018206000c5238a2b0002287c19e8c8f006200bc016890512ca1c241868a1b0fc234bc2b5834b144e0ddc50940018006291c50f8103142e32b45058a0707ae0f5405183430662000419f8a13049a28ec69983ef10e900060018a47143e040c50b8a2b195a0f6452783c300be2824016802b000228143f389d713b2277c4f0888710fa220444189f712ca25244608821026e06d4348810b03ae345e45889e511990dde395874106ed32a627e8d1691cf239c1e1832f068a32a2696c35719e108fe1ab823e99d718ac40b437786ee28ea669c031005a334a4a2c39d063522961ab82e708091a46018802d0056190c348868f0ade289c2cf85a50b521164696487b811e21ec452400382062514001812b19d634d26a2c3d9149e34ee1e1886c9a730e441c04ceb866e00bc0168c6b19d6285c50f8859109a210442b8d2f1466292c5278a431436193c17783911a720c3c51389050b8221f451189911a4714bc34e4ceb98d6337c1e18a1f10b2213442088571466292c5278a430c9e21b44fb8887131e1a7434c852f0c0e288c2e08a268caf153c63e4003928a040c001865718da287a32bc657122f28cc42c8a1e8caf34fc3f48a1f109a21046978a4b149e) (ReplayFast.packedGroup 6 0x8a437b496b92d631dc1854c41816a02cc04980950fee1fe43ed87b893d72b5c7228ab292df1e1c230896591e22072433c86715ae26542de85c71566172c54f8ab7157e155c35a85f112ca2b7c32c896f19ce2a9a4b7c0df1ba6258c4fc896f13ee162c22c84611596383438849db816602c41ad8c4892cb2654038806d10ce2b5c2de89da90cf2afc036807110ce196456f896513b71fdc31f489f913e023a4b2cabf10ce196456f89950d6a16ec3158adb156602d40598d6515a61d8c70e48c788c21642433c995157e155c35a8a55014a282c2f8886715be36643f389d913b6275c4f689dd13f225944f5897d139627f44b785e30bca2074410858b0b1e0afc28381b308360304047889d13ce231c448894f1b822adc3158adb1b4a2044569817d188137066e9856702f613640ae84b906f21d5c3f14d9990ce2b7c4ca86b5157e17c46cc862b156e314c54f85c915660cdc2ab80b3016237044ee89fd1c6137064b389730ace122c2c54c53867a314a6ccc337132a1ad42f88d9915b5219e4ca86b510ce25366f98aae911f040c0a448678fce1fdc55f855713ae27e44b7858f0b1627644f689cb12fa27ac52a80a5141617c456d88110bc6179426e817d0546140420d80c100d6223c40189e51556219c4a68375002612e436d87e29acb1f643948d64932b2afc0368071158618e431e89951b82171456b85ad1576170c5598e3b0be2155c3228e3d103a1e047084e47811e22844e088b7021138f64fe89f713ba27e44b9898f0b16123434a4995958602d405985f11c7a2b5c2e085ab15662aec3fb89951bfb21243ed499595be1914569852f0d2a26544cb8a011b6237f2721ce35155d38f66e08a9f0ae22b0c2f886491c7a16a45598e4313ba276c60b8aa71c9226544cb8a011c8d39260588df515a62abc42883af047e1d045514e478c9220743c08e459c2238ea721c0b5016617c44c989fd1bea20745698781155e390642887d69c7b2b0c32487e5153e2aec2eb8557090e39044ee899313fa38f2720c0b5015e25cc2c58459094538f64368649103a0afc2ab8a55014a1a6434a81d11952023c44e889b13ce27944a789591c7a27644eb89ed13f225f44b785e30b16135c20d85311b6212e271fc08f1142270446881d49c7b02cc058886d182e0f0c5538aaf075e0d0c2024e3b8e762b4a629cc53154d38de4c9869e9ba30cfc6e88aa29c5b265c4ca45ed955e38b42f68ad71c6b210405980b107b238ce1a7840c8bdb38b405980b1155e17b41ec83431056103243ece37154517b671685f10bda2a9c71989d910fa27ac56d8aa71c6a38e61c888109c672abc7198ad3016602bc3f3833b15461c8c71bcd85159538d64018aaa9c6738b47198845155d38ce2f68e2d0d431a845574e2f9102263a350c0b3016201bc03683d9081a102c1a18803078117b62f686a1012a0244310862b0d05304e0098c13119938b62f686a1012a024434486170d15387e3c3881c8cf31dcc56945ed8cf22b7c70f8adb0c8617c404a80910bda0cdc5578e2d016602c4206840f07860e2c4108de9925220422f6c5ed1c5e1f9c56b4887925220722f6c5ed15a619e456f8643016a02cc04a809113ae221c4fb881d0f0238b43eb46a5816a02bc39a8de88bdb19e470f8adb1c5e2b5c56f86430be217b43528d99155e0d2c39e8aa29b3302cc0588e3313ee221c4f48d99102138ce05980b11c6320841e1840d155d17b633c8095012217b2717c6790d42025404885ab1bd61fbc716c6a50bd938ae1e68aaa8bdb17b43434e29900e2b3a713c6991022389666189909c471fc41a788609c430d540a84e1f8d42025404886210c561a1a70ec7ff159d386e00289928cf301b4038866f0cf21fdc31e4d59822e356270cc0b501661f5a350c07100da1a842f686389c2f16e46774e15954e384e11482789c2302d405987d49c1f360c5514e0d8f02207262bcc57011d382e23b85b5094d38262da87f09c0b037c1864df58a5e1a52350c6a10d4a37d43f58ad69c03037c43a8568934727744d14dfd8ff22b3a6facdf50cca2afc55b85510d4237f45538aaf0be238047028a9f1c0f037c64ccc990ad1381605880af1c07045c1a681509c0302c40578337067a38026fec6a51bfa314e6298aae9c032a7c6ffc11702a1314e05980b118a537f66fa807100da1904332863e9bf711646104df992e227b44e54df78a9e118421b858b184e159a6fac095012201c403685ed0c7e1fdc3454df3816602c419b8d9490ff21fc4ed4df1871620426f7c30d1216220e441896b1ba523064608dd29bdb25bc443898f0d3137ae1a78aae9bd312a45594de79102275a6f2c6f3158d378e2538ab29bc336bc40e4ddf8a9e159a6eec52f1bb7191434a4dd9816602bc1a98d829b631e1440e4da3959e368c56787691b62212456d4dd7875e2aba6eac35f0fd9374e2a785689ba302cc05783371b05373e12987189b9b094c38a4dcb8c9e20726e4c3490635371e1a1840e9b8b0cdc3f34dc38be215fa6e0c7f715bd36fe2ac88689b7b19143278abf10022b7a6ddc7fb0d1536e642788169b6f214440b4db58aa6155460a4db390921fb26d8cda51b4536be3c087d490d7279c4354c1b9836023a6d6c75d09ba12da6d5c35f04f1338606d830a9897037c6704839816a02cc41c8c4a9b53093419a4da7911e))) (q (q (ReplayFast.packedGroup 6 0x2d42a64547816a151a2a5c0b50a95152605a854881f700d407d40fd806a03f207fc03501fd0bae05982ea85d302cc17441eb816207aa0f8c0b103e1014e021805280ab010c02a41ed816207b2619c049186530460e48c108243011409044538072114a080c03502010bb605982ec846b00dc11a41ef816207ba12bc04704ad115e01c845688ab00e422a4233806e08ca117c037045d08c601b8230845b00dc1164e8581623b12733c4ed1ccd3a0e7428e82877b00e41de4f1580a20542789c47f0e31315636286bf03d217524e5c9ed13963152788c51f0a221f62787c7d30a261f6a752c3cd1d493c3602884a69363271c4d84ec19d822e3a785c5af0b393c2667d87e69e0f01440a94f05844e09e2781c8e91b95241e4ee89069e03089c37a49ad93da26b244ec18d0811224677a878f011e22744f388910ee21dbc0354eff888610aa77ec55717053bee2a186c49df30354098489b9136023a77bc67310693bd63068ef387322042778c65510413bbe06d839906153bb60c4830a912f01ac4c688969dd71964774c5570b153b9e2fb8b849dcb06fc2064ee3998625c2770c763172521ae4358012926f275449b4edf81a60c2a76ec95b126b279c49a497393ba25cc2c74edb8b9a1fca76cc05102913b5e0e784049dab1e04769c4590e213b4602885cd02a13b3e3b48b8c9d9b113437d4ecb8a821f6a764c78d10393b1e22186f29d8b06e40c681ec9d67216c3e94ea59d8a2e0c1a58eb31722200c5ca87ed069634bc08188591d4a2e1c4fe864f13ba25cc2c788091d713b161a5832d1d662e441268b8b1c122db43928c5d171d3b0e17387d29d831d8c5c64ebf971e3a9e7538b929d670d2c196824d17163acc3948b6c9d673acc5c18a73156e0d2c19682491a5e047c0518a29048a04740138479049a2e2c5f9871d05ce14ec5c48443085614643ea4ebd899210aa75dc53b0fa93ace759880317293ae62ab8b849d670d2c1968eb3049a2e2c3c6880717193ade42d8eb58a8a1f62759c34b065a09345c58245049234bc5398ab714522fcc38e872905ce2e245b68ead164a3acc7258c1715d6043c0288e87004e028c23684430a76128a759c64f19122e1a758c46d1d5f110c2524ead86960e744724eab80f63aa622686f29277279449d4ea78ee62e22752c85710b221045c78b87172a372c436878707862e2c751c24d06593a865c98e9f8ff22e3274ec25306693a6e3f38de70b25393e4f789930c1a393c4084e9989023a5e287851d0fa93a561f08c329d2718d4319807a9d2318bc318807a9d1f193434e84fb0b153a3603b807907713a2e0e583e89d130c7c18d819b01f93a1e1eb8113065d3a16400880916a53a0e5db880316853a0601c86f69cff272c3f14e7d89121a52692c0471a4939ee01a80390af939e659f8b3d168639de2a88c289ceb0aac1dc4e7380c60c2a738c2c50fad39be2d5857a9cdb2a4c0514e6b838e1692734c6cb0d9a2f4a44dc9e51135399e21384ce9bf31f8c6fc858a9027204c71e8acb1cce2b1a4dec9e51379399e56d8ad70e5e39167228ad29ccb0bbc1844e3d902638f2731c1251ba5396641e87ea9c7b38f456980b5016639643ed488381be220c4f94e618f321f5272fc5c11bd5397669b856692cf27744b34e5b8ee62b6a72cc857155d359e35287fb1acd22fe4ee88be9ca721043f74de390ae1faa6b3cde315ae17b4729868d1c52359a72bc809077d39563f085689ca72aec6f18ad700da01c43208aaf1bfb16ac477494793ba251a6f1cabb0bda02cc057806d00e2204c6f186411bfa2abc5658d8515461d045598e518b52303a6f1c5ed016a02cc05880af1bc61b1c2d78ab30e521d045658aa31b0a2aba6f1cde31c1936966d28ad29c9f060c34c4e4990021a926fec71d0e522b1c55985a91bf938f656d89950d4938461e6840a9bc71a944098dc195b626563b18805159d219e21b856e90730d8c20248138ff61a962f680b5016201b403888670d4a18e431f88130d8d1a964ca8ac71b822b5c352872f15a51a964ca8ac71b822b5c43385ed141a01c472488391576167423e847708aa1a9241ccdc115ae38f43158ac3157e19142ab8e49132a2b1c43380b5015e384441c878115be20744fe89dd12e6162c22c87351bc5393605a80af14ae025425384a908821212725cc63103939266e08ad71596265438e8ac69b83370471e4e33816602c41e18e329c8b02d405987690faa1e645674e3d8bda219c03680710c7a26545638adb016a02c436387731c1b38345694dfd8e5237f2718cadf1be7211c55749958bda02d443380b100da01c44ca863d0d8e37cc56b8e2990b22aba70cc7631c522aaa6f9c867132a01c403685ed016a02c431e86c71be6383642d8aae9be7219c4ca807100da37cc31f4dfd9bd62aca4cac8131b822b5c4ca88670bda02d4058806d00e21b1c31c8e191be72b4c6f5873b156537ae05a80af056937064338dc11bd61fba6e0c84d155d27de0a98a9e932b2654569878110ce2afc2f680b5016201b403887f715be27dc31c86c71b33214c5574d499a92159a4fbc5f10c562b0c324881d13ee27e44c78df513d535962308df518ef38bc2c54c41816a02cc6fe49eb8de6113c5594995816a02cc3ed8851155d219e2f6806d00e2265434686b510ce2aec6b385a70b5e18fc62089ea9893) (ReplayFast.packedGroup 6 0x25f428380d50d9e3d027aecf5b01be0c3410a8bb917362eac2f98dd29eb7296454e8af11e9e2bba7accf2117d93d5e1c68c149e7b3cf45c88a4714922b5c5e08b1915222b545e68bb3169e2fac5d18b350be615441778b671ea227f44fd8a0112ce255c4bd8e2d0ad23d5636786d10bca1a6405d817b01be21a40ac8f53919a07527a8c2ef0aa217cc10a8821103a0f1c1e28f3306723d3c4c9899112ce239c4ab897b0ad2162c36786d10bca02ec2838c0a9e9f15442f986950d3232a444a88d103aa05e40c085e50ad23d364b3897e9e6720847a689931322241c4bd8f331cc93d3641083c5078e0bbc34a86991952073c6048409129e0e2c6458e6509aa240c49789310bc61b3c36684b89e7b3cf47a5cb030e6e2d1a7a4c36f18113cf679e8f43161e2c445848b0116162c3417785570be63d1c7a489fc9e8f17cc40e87810e5e2c5c7a389931e93259c4ab86e38dc6159a7a3c6950a461f427a2c5f313b2278463a897b12fa38b42b485e50bc61b3c3688695017613e46054f4386761cdc5964f3d8fce27644eb89e118ea34444bd888118b638b4410881d078e0f1479f82ef0e123cf45878b1116122a8452e8b0b161a155c2c585f30bc6163c4be85070ace15a420a80b91e831b446054f3f964a2cac5308aa516522c9c2f985510b1615a434c85e50b1e141c0c080bb024a302445580e29e7b1f9c4eb8c5b10420f141e3881d13c238b444089d912f60bbc39b8b8915022b145dc8b9b1756155c2c585f312fa178c283869508421d5c26b8c09129e12e279dc5570b1d3ce634c8d1b0c0a306a79acf351e6f2c1419d8b209e6b1f9c4ec89d71a2225ec62d882116ae2c145908b5d16be2d645ad854f05de085418485f31e670dcc2f24f319e623ccc5d4865917313cce324864f172d3cc65e28ba70c8a2eda6a3cd4717813cbe5e085f717653cb633e867f003d3cae288851b094d3ca65238bc115222b545f28afb0d321a540e981d11e4f14b42948c1a9e4b03e41d6831c9e472f142fb8bb69e432f4439b8b1c9e3f06fc0f64f1d859a0b44105425184a21c6278dcbcd0ed22f7a28bc51b0a2e10aa78cc049008a1682740c76315f139fe28d848495372ef42fb8bae952f2f8c3b48bd094e729cc5ee876917952a4e01b8e80951f02743444685806e00d418f46818d0a027c3404a8b83921682543c09b012e1a22541c1c9024129fe399873d179929ee057805694ef33e46b54a738ec61dcc5e44a6f8ee62f32535cbb90bee2eaa533cb970bee2e62531c57d033a15e252fc11d065d296e71c8a578ee62cb2506c045008e0cca4fcc049008e1c624eec20713b927b610a8c4293cf1c6c58949e5863e0c74156822e93bb0a9c1164027948a009a4eaca2d13b9274e51489d493a328844e949cf949a27424e6ca35139d272652489cc938f29444e449c19482271a4daca25138126a650c89b4933f28444d4499d947a267a4cdca391339266650a899a931b28744cc492d94622632051ca0d1259010e019804280af00cc02b40538066014a02ac03300a90136053804c809f029c027404d80760132027c03b009d007e00f80a2803b0074051401b8036028a013ca8f004d277653b802693ab29cc01349d394d6009a4e8ca97004d273e53f8026939b2a4c01349c99536009a4e3ca8b004d27065378026936b298c01349a994b6009a4cfca87004d267654180269337297c013499994ce009a4c6ca7b004d24b652b8026813302640134097812e009a024c049004d011e02380268087010c013409b8136009a022c045004d01ae496806a802724b4009488d925a2232047c98d011d21de4c6887691a7263446948b9931a22e246cc9c111b122564e0889490f3270443c4873938221ca4cbc9c11351254e4e0895291af275446b48a793aa229a437c9d510dd244e4ea891291c3275447048b593aa22d2456c9d51159222e4ea888a8dbb279c36e498793ce26d24c0c9e7130d253e4f3894e91ef279c47b48df93ce237a455c9e7115515864f28560924b279449248f593ca23d2458c9e51161255e4ee89568847277421148a393ba228a4bec9ed1cfd25ee4f6897c923327b448c493193f224c244cc9f9113124be4fc897a914324bc4504921925e2482461c92f118503264cb80c892ef265c4c04961932e25da285c9c70a15080e4e382028fc7274c3f1495f93a21f8a4abc9cd0fc524c64e487e291b7273c3f146dd93321b7246cc99d0db9235e4cd86dc91ab267c36e456192be1582453c9610ac1142e4ab850a884724c4211420391b2080a451c8d70405228646d82029133235410140c9914e0322047c8a3011d2256450808e80d722640354893912601aa43cc89500d5004e43c801290ef21dc009487390e6004a437c86f002535d600f8d749e2f1f9c5e04e9980923a62726c5c11c99340e3698d029da30da476d4e9580923a52762c3691da13a1e1a68e869af31cf46bc4d7b90a635ea61bc049186d0b5e05582d683ab02a40ea41d78152075a072c02d01c9085e0178216821700f40854109807a0422233c04108cd11ae020846a88d30104234443b806210ea61dc031187510f6018843c809b00ac0264531815a14c2027c02b009d038e01680e293b721344ed4d438092350a6bbc0391aed35b601c8d6c890b0124242448180921202241c0490905015e02180568a9b)) (q (ReplayFast.packedGroup 6 0x163c0018f651f033e045b54f6583663d0c02083c5103a141c44a889b115e23447cb85e50d32055c7b24f9785de17e42fa8da7071a0c3c73280b9067203927c8cf911f2b31b45b44f918d9a31b47b14f6586e6075419c8e6499ab040c66a8f638ff22d8a7afc0c10bd5315e02083c5103a141c62b84689e8702b4054869c9e6b1fe45f14def98da2d72374c6e9078637bc7b28f351e853d165dc8b9b0c8a2eaa79acf451ebe191479a4abf957e007c00d801d12593d0e7a18f6317122f3451b8b1115022ee45968b9b17563e3e19d82ef0a9e17cc3f389d913ae278463a897d11023e26716858b1eef3d6434a4f639ec63ddc5d18b0b14562ae453a8b97164e2e6419d82150aa23e227bbcf5f1eee3e2e580873716693dde2a78f8b1eee3cfa7c5ca2f14f22af45868bb3042a0cec7c4c7e71ece27627c1cd170bc93dde39b8f769e873d0c7ae4f7388763dc600989389ec322c40844f59883e13ec2b4856701b2122426f8f889e873d8c7a28f351ebe3d843f28f771e7d39e62e68d329bdf3cc473c8def1eb220844fe89fb1402259c4738cfb1c5a3dc47b98f8b1f1e155c2c5858f1f062c247a18b909f0725ec62785f30ad2178c2b386950d32060405c841b09b210dc0568f829f1f2e8c7a18b0a9f172f347a18b109f0701047ca4f7f85de25f27b9cb0d17663d0e7a187e69ee32c3c5e08f431e2d39e67988b45167e2d4c50d8a65168e2c7c5a18b410be620847c1855113fa31d44bd88e71cf2377c6e985e50bc6121c21980e101b23e426f7cf311bde2e545c48b8517062c945c988210aae0bbc4fe8f8f12ad37be7988def17362e9c5858b97164e2e6441082150aa23dc44fd4f6d86ce1fba6f7c54f1bde2edc5d58b29176a208417789fd1eda255a6f7c54f1bde28dc5408bb9165a2f442f982ef104227f44fd8a0112ce239c4ab897b1c5a159c6e9858b083e178c34a84d9091203647c54def8a9e37bc59c8b2b142e298455288210be627f44fd8a0112ce239c4bd8e2d0ace374c2c5858f0bc61a6421b84390866060405c8f949bdf1f946f78821178a3ddc58e4def85de153c4fe89fb12ce239c4ab897b189e162c6f785f30bc614047b94def9efe2f0a374cdef0fca1ba43fb8b9316a22ed45e18b37174a2c6c5e786451eed3d263b08be68dd33cc43748b45167e2d4c50d8a6515522d1c58f8b43168217cc2a88f8318ea25ec73c85671ba617942f184870866038406c8f9112c22204500898f1042207434c81a90a060afc7a4815c9f23162c2c78f91035a25f40ae82f110de23227c1cb3f168a2d0c2a885f3155229944b8899113f6162c2c786950d32208440e84fb034e0afc43d8895128225744658f970bca25fc4b38e790ace3e0c24384390f0e14c27cbc1a7018205e40ae4f83967e2d0c2a88b450be639e42b38487086611a2374cf310dd22ce45928b2b165a285c5308aa516522c9c2f985511f0631d44bd85670bca178c21b8439086605640ab815b1f2a162c4b08a01104220741e283790a0630244be86d110d53e562808f9112fa0bd443789511f27224c3b684b89f231b2c3688f749f072c94593855112e2163c0818cd516411ba61778f310dd22e245c18b9316ae2e142ab8f8312fa3e3e3668e9e9f1b140426e84b89f072e142ab8f828dd31ba47994f8b8a023e2621d8933127621a436b84689f0f0f147a74f6f878a391a799cc6d16bd1ba61778f311ed215447998b0f1542284c52e85f31f0e31d44be85670dd23dba7c3cb0b0aa225c47c2c58f020633545824f338aa23cc43f28f331eee2f0c5ae8f7f1f0725c42c78f81820633527bfc2ef12fa1b347bec7f917793dde2a882ef0be63ddc4b889910b16163c34a869909f6000c0d38f7d0672345c2f2897f12ce3dcc4ab4d17834e055c0ad81d51a2e04227bec0ad09f6010410a85511efa1b3c3688f7312c625b449788850bca178c732815702b6135c7ab4f738da21b3c36580410ace374c21b80d91ee53df605682150aa20bbc4ab895f0fc625fc64088850bca178c6e98e6502ae135c06f838d1ef707547bcc87911a13dde2f9855105de31d44bd897d189e159c6e985e50bc61b2c36786d10d9a10dc21c80e101be03640ac8f750b1622044c786950d3213e44a9c1d50972254c4684f75808214047b9c46900262502799c2150aa228b45d38ba515762ae453a8b990be62d647b8899113f620841e383c5069e3d3c19c8f329ee329d455c8a2b1edf34d47b34f6d8d9a3dae3fc8bae9ed331b45ad4f6785de31d4688897d061a399436786d101c203641c688691b4e18147a8c4390acd37be6f78f510fee2faa7a8cf511bdd3d963fb8b509ec71fdc5c94f618fee2cda7afc7f717853d467a88f5d8fee2f3a7aac86f12a13d4639b8f3e9e8b1fdc5d24f41965219145934f3f8fee2c6a79ecb87170a19145c14f358fee2ed26f7cf311eb23cd45c88a4717822c645488bcd17662d3c5f58ba3166a17cc2a882ef1bde27f44fd8a0112ce255c4bd8e2d1eaa374a6f7cb4f16ce0bbc2f9821515aa2a4456b8a49148e3d4419b834d15f6037c6f74f359e963d647988f351e7a0cdc1a687e713b2275c4f08c751a2225ec4408c5b1c5a208440e83c7078a3cfc17787091e822c3c5888b09154229745858b0d0aae3d127a0c81d1a2231d47ae8b89156a29c45c28b8315d608542ab858b061a) (ReplayFast.packedGroup 6 0x28f45658b610de611443f58c8b0ae2205a620cfbb1f6631043798a9308a21fac2b888170ff2322c5b14fbd8ff22de27ddc7ed0fd60d3c2e08fb98e7e2d527dbc55705de1f942b18df912fa24c44af8971132227ec48189770b1e20840018f651f6b083437a4fa99f521e1c7d9c7f917b93ea63fc8bd28407158c11c86df1e62080c5da8bc3166e2fac5d28b1b17de155c177833b0fce27644eb8d1112f625f462d8f568407080c7cbcb011e6a2cd27c6c73d16653cd6379844f1e671d0459142039e62080c5f68ba7176e155c1778b1d06762f143f389d912fa275c440858b083e11642c789e11c5a34445b58f350ff21b4c36d8bdb1e662fa45ed845915ba2a6452785630e221c5416887b909ee14647d88f8d016e094c4e34f8d802621a44a088a908d237d42fc85f51f2e084c6d34f338dea1c4438a82051f51080e798820317462c2c19d88e9103a1e043fc8b9f1b621e345d08f331739080e79882030fba3e3458c8fb313fa239c67d858b182e11645828ae10e021fe45898dcd0e221c541688fa90f722c5c289873b160e113c2e1849e9f6720743c087f9162a1b4c6d88b131e662c5a7c6cf3104063e344fe8cfb1f6a3ecc7d58bb29f6b3eac5e04fb393fa33ec7d587dd1f3e1b4c36c86db16ce280471689fd11ce162c22c8bd71b9a11645eb87150e220b447cf87f915aa2a445238fa917ca1ee427b85191f62272405b886b10d224f42348df50bf217d43b38da69f6311242154fa98f421bd4379822d089e114417285470fb53e4e3c087109f1b3e344bd8d110fba1b7c40e87811ebe0cec7c987f90fce2ebc4eb86d311022eb4769858a9f270cec3848821078a0f1c40e87dd0ac63d5c53e8ac10ff22ef436c86db0eae1e3c2f5889f02b621ba7abc33b0e1220841e283c7103a1f743f389d713c22204716858b0b1e3d0c020841f0e16141c7b2889f041e3d5c46b420385de080c58685571bf225f422c89fb103a1c143c087111625080e1778f8d12fa155c2ac855b145e29e455e8bb306761f9c4ef89d718b6208440e83c7078a1e043fc8baf0f1a1e3c5d6889f10de1c4c1078283046e080a7c6c9d913f63eac7afc81d0f023e7c6d8878d17ca2f5c799c6f30fa21c4422784510dd3143c2a342399e620db43748239179e2cb45e88bab1ebe3ccc5e64f5f9736155c1778bb9158a2a045888a370ac63eac4ec89d713c234444bd897d1102316c716858b0b1e208440e8507083e06cc1e2889f1eca1fe41078bc91eaf21bc3ab8f5e84730db437485631e6208e47ab8bb517862cdc5f58a4b174a2c6c5f785571f5608547d44f579e623d5c5d18ba7161628ac55c8a75164e0cec7d5821505de27644eb8d1118b61fe41848821103a3ec45cf4f8b98121dac60c4f579f163cc41778f571f263e345db8a2f14f22af45868bb3042a0cec7d589d913ae1fe46888c5b175e0c24410881d1f631e3c3b5876d071e3ebe1e38fad878a306a7c6c2ef0aae24c44eb8f8d17da3eac58e4f8d85de155c4be89fb103a1e047c68b190e3a37e47698b129f1b0bbc2ab893113ae158c10a8fab148e0bbc2ab897d13f620844af897712c224c4481898f1f1a37e27d5c33b0fcd3e4e7ab8f310d9a3cd47b586cd1f263e027d4c9d913ae2784688897b1102316c716858b0b1e3d944104f938d9a3e7c19d87e718c63e4a7cfc7f917bd3e4e10a86cd0fba158c3fc882117be28fc19d87e713b2275c4f08d1112f62204716858b1f1b3d942c74f5785de2c3c5d48bc10aae0cec3f387f913b22ef4366897c84733cc411c8cd49eab049434c4cd598da2d6211cc2391ed125463f7834f06aa2b9a11cc5570fca37bc66a83c304722cdc54a8ad914962c6c5f782ef042a21b45b489fd120e239c4ab858f0d9e1b447aa85f90bea3d5c7cd8afc84730f0c2ab82391672285c5308aa510da3e7c4fe89fb1402239c4ab897b1c5a162c17a82f71f1a21bc4a88fa90bc61a542f2850109ae055c7c94fa9942e29847c6886f154a17e42fa88930eda3e427c6c45d11d62c8a11cc3c30aae1f941778f8d1262257c4be88db1bf2263c481896112ee27ec0208f430b1e20840018a5115be2c7410a8f351f5217c474985e30d3217946c782990966106c25781a702ae056c60c889310de302411c82029f532dac10a8f9b15fe0ce47328fa58716205a7c6cf8d0d9a3cd410a86d10d9e0f0c2ab87e510da27f45008f55120e239c71685f90bea162c2c78f430082000c7ab8fa515ce3e9e2e28d329f4b1b347cd8f9899ab33547d1cc6d16413e86081832e9f3f1b347c8c7f916613e160ad8c1499ab155c1778cd516363e344af89611f093e363668f818ff22c5266ac2ef0aae1f947c88f8119aa2fbc43689fd1eaa255a66ac2ef0aae1f9466a893112be25f44ab8df9131e25844bb89fb123601047a186990b1e20840e78b6b00063cd46c7837f07160d3c2044f558d9a1b44367855713fa27ec473897b0b16163c2f285e30082000c0ad8f551f193e0617785571f3e257c4be896113f6163c4108f809f3f17d42fc82150aae1b3c3688cd5152a2b645258bef10da27f45b48f9b120e239c57e858f1eaf0ce40828f571cc933563668f350d9a155c43689fd11ce33542c74f9d90d622cc0844f9b8b8a3db27ccc7f915ed3e4610a82ef0aae1f942b18f911262257c4be8df9131e240c4b0897713f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc4ab897b0eae178a818c5f30aa20bbc19c80df1b3a258c4b6892f110a17941b9830aa05f0ce463dc0df18f63672609c9fb12f627f41778c1317222ecc2a885f30c92255c74fc5e30ea23e7a609c9fd182619245c28abd14f228bc48388bf12ce0bbc3f587ed0b7216d419b8aef16e2037c186830b1aba083c109838f0d1e36742b79029086a369a609cc13170a3a7c5d58abd14f228bc5008e2d13fa241c4b382ef0fd616e42da8aef16e20ce406f830d061608341078213071e409c6d39029205b15ac815c42d0ded40a62a9855510d1409e3028f5e9f3316e47b64e9f8fd616d439c8b70982727f44b38c131d3e15442f98d9d12a216e47cc4c138fd616e469a8c12a04b37d457c4c1393fa259c4fd82ef200a2804716897b120e1c1c81185510be6255c2f28d9d0d321b6c0ab815b02b2296460981d4a04731b45ab4c298aa217cc6144f4785de2c6c5848b0d0aa217cc3248fc31632407c40e87811e8e2c443fc8b151f8236c45898b17204334a46ab8feb0fa13d1e32485511e8d407e4fe8a0112ce33ec71685690ace1f9c60b86950d32034c247833715c2073c58385b7203b045c0a6501b8b7234ca80cc55f10dd40462738c189fe71fe45e442398472080c8088b111f0e2c6439a871d160e3fcc5895017878e2082808c239040640447c38bcd0e421ce45be8ff317ad40565648a851835404e39b8baaa023401c39b872b1fe62f1a803c7371f131d045ba423984063e2411c8643200e2c3c807cbc1201e39447fd500f97821d045b9500d8b5a402e08b859ea00f08e43218f890406401c3248b0d17664024728872b175940263a08b70a00f08e43218f8904062fb458e8fff1ca2400a802c6d9200315744be423d83aa1a7a11dc23d0476302a11ccf89040608e45f68b1d2002400e3958bdaa0032c747f98ffc9fff2c747fec741170108e67c48239161e3fb45e04ffb8e562eea7f6c74117ee2dca11ccf89040608e458d8beb1fda3fe63958bd89fdb1d0439e8b7f17ce39441838d571fd93fde40e87811a523e5e3a08b7e84733e5c11c8ff716322fdc3968b7c9fef1cac3948fe597ee2c1a7afc52b0d2908e611c89fd140233ec7168f5f1fca3fce72883071a52147c7f6c1c90d0d3f965498fed15ae2df45b38ff317ca14bc34a85f11fca1bca7f9ca931aae1bcc7f584510fb6322c1728e93102d3fb653d87e7182e0cdc19d8b0715c21cec2d68117162e167c0a88d571fd93d7e5eb8fab162508e640e8f5f0f0208e4694871108fe3fac3e88ff31f661cec7de4ff5885a1bca7f9c81d1ebe1e147f8cb171fdf1d045bd4feb9b02151a11cc81d0f0228f45658b6104721f443e982e51d2636047f54fed837e1a1a7f5cc8b102d3fa62bc8fe5902e11446454fe1869a3f7608b832e9f530e3410983089f1f24ec4994f8984063e1e2d587ea9eeb157c2ae81591815345e1a78b54847320747d48db10f1a2f52101cf3104721b7c1018d1717262ed45e18b37152a2b645258ba516362fbc2a785f305de37ec41083c7078a2da46368beb06761f9c4ec89e118ea38b42b480df1e9d37ee2a789fd1402259c4738f8912ad345e36f8f311eea345c5f68bc5149e2a6458e8ba7172a2edc7c78b389a2f3dd47988d1717062e8c5858ab914ea2e5c5938b990aa217cc19d87e713b2275c4f08c7512f6316c71685690bca208406f81591f0d345e7ba8f310ff237ec5928b0116562cd45948b310a9e17cc7ee89fd13f628044738cfb12f638b42c787e70bca1a6419f8d169fbb20746d887810f1a2ccc5908fe1165d37ee7988f750ff20bbc7f285571bf62c3c5e08bbd06763f0478b8fdd17753f961778b85161a2ecc5d7854f06763f043f38bad1fbb275c4408c5b1fab162c76a881c9bf70bbc36f85571eee37ec7e08b150e562f7a7bbc55713fa28044b388e719f6255c716858b00823f543f3833b1612284c7bb4fd580822e445238f769bf7155c177881d0f023f746d88fd51fc617cc7f28dfb0fa21bcc291842d0d2a3f9e66b85669bf720743c08dfb162d308661089d69fcb2d9c7f08be49fc72d5c5c78fe18fa61c4c37a82e504a608b27eacbd71faa2c4c5ea833b0be61f443f3852313c23f7e71686949fbb20743c08b1517be2f4c6fdc33b0fce1c446fd89d69eef17cc7bb4fcf971a36c45c74f759e623f3c5e28ba7172a2edc59c85f30a9e0bbc3fc8be31eea1b4c6fc897d1262116423089711322258c5c0858f0d2a1a642b485670a460494216849f0b9a2bfa7bac2ef174e2e542a78bc50be6293c3f587ed06aa2bfc2e880df090e374c4b18881125e24c42c5858f0bc61b6436d81051ee93f3e7e78cd49fb71d442f14fd996de3f5e3c38d1f1be93f3e7e78fa29fab2e145c58b8d0aae3f027e7cf691f9e37ba7e9c56b061a3f462168bfa9f9f0bbc3fc8f310aae3f3c7e08c6d16c53f3e2ab8f311fa21fac2e68fcf12e231d47e94fcf9f9e155c2c584590e221e0440e89fd12ce3f4e6368ae71f922d5a7e8c7eb0fda0d542e84fcf98da2d827e6cc6110393f2e4b78b729f93037c620c5f30ad1080e11c820318823e527e3c96f16fd31066208fc598da2daa620cfa31bde3cc466a8f6918823f0e6368b049f831b4c3c6897d1f6f27ec40e4c4198823edc3f585c10dea1bcc2248571102e0ab41168fbf840a37343898fbb8a3a12027dbcfb70da6) (ReplayFast.packedGroup 6 0x27646888fa92096278471689d718b6048c5258ad9152a0bbc15983c3078e0f141b888ff0ca60d3408b906f066608dc44c50878ff6080a842c4530df1420e2a78ba6a1030c343668cdaa0ff2c4419e8ae10c86193c58581170b3e16dc39a8b06a0cf094c23f90509e7310dc2b548ffa0ce075479c42b385de1f9c4ec8d11061a037c06c8fa920961c1c4f08e2d13ae316c4ef8cdd1232207c41086550ca60acc837889b1812222446688ff1b4e0dbc81081d502be1a7c1c3852b0a5a07ec02682d704c10ace15982b9057a09841c3815f0e822324445804ca0fb0a741c2507b8572306a83cc97d0ad6106446a506f8fce276463a906ea0eb1f9c4eb8c5b1042194c32a881f13b23444825891918ea083c01782ef20ea246463a8213041e085401782ef0c0a40848198897181225f43c887950572235420c837f060a15aa83ad06b20ea154c2b39077883225f283ac87310de232c44f815f20e70ae41c3506984221f9c4ec8d1120962464177906b20e60c1483450738fce276463a8c990ade40a421c8da6a0e31f9c4ec8d112096275c62d8c75103a207c32a8653078a41be44d889f1812369c810843120d621ba836c7e713b234447d4904b13c238b463a8a1f14d22ab4177881f078a226c44f8c09119a369c810843120d621bc107830d01be2b9c0ea81170d3e167c29585b716a941ae2aa80d9193110c62a984310acd41a61c0846b06fd419e46688cf11364084832cca90d29418e82c8286a0c32e7c7cc8af6a0bf1e1c5b0505d97961e145e4505b96c61e145b2486781be219a82cc5530db2255a82bc54f0b1d41562a78956a0970bbc1c780e10615185610186150ff6412a829c1bf0815414600f801b008d41068208ba4a09f0c2c0bd8380a09b13743ae504b97262c6c5f59045179e1d04824cbf716fd411e1b788f7050e0e1405d815ea08b1cdc5f55043900a2f82820c72b0e822f647288b7e9f171e447c5503783aa1a6a30ac2030ff63e52270ca4b15b21a6434e84e100d6262c30a446b8572338a11ccc130701080e101823908d62ce45808b371f462cd481b87e70e561d0419f8b2f16462b8c81dc477183940de5928b2b165217cc2a8864913b2275c4bd8c5b0bca178c410881d06f225f43fc8757166111ae11c846b17862c3c81b8bc1067632445c38b0f17520cec2a88bc52076410464c8ba90cbe19745c38b0f0676154406c9042a07f197c32e9005207d410e5608a3314fa0bbc3f389d913ae31d44be8c5b0ace10647be903f8db621ac81f8c08a0832e1c5d48b0f20763f8c19d8ac1146629f45e282ef20820c2c1c78faca0832e1c5d48b0f20763f8c19d8ac1146629f45e280e11f5b15443f389d913ae31d44bd8c5b0ace17942f18821103a056426c85031f5940ee5878fe3158228cc53e8bc50bf617fc60c8fab13ae40ec62d865d0cbe1fe46048bbd207f0f1481ec791103d40ee5608a7d178a275c62d8821103a1fe41e383c5177a1e3c60450398f321c4281bc46b1bdd40d64858c811ecf3fd42b54f4785de3ed41864c139242280a325cbbb0f0e2efa235c2ef0472080c2358a4f15322b7458e8bef172a2edc2a885f318262fb419d87e713b2278463a8d1112f625f47168d9d0ad2159c7f180e101b210647a3864b0ff22f8c36d887310d2234481b8da69e8f10642f1869509b213e46d38d8d10d21b6c25c4c13972a17cc2a88b1d05de304c5e8901b15fe0ce47da8c7a98270bbc10a902f20362bfa235c23904063d1c235833b1826192432a8653170a28bc53c8abd176a1f9c4ec89df13ae278463a8d11135a337462d8e2d206a302444f889b119a23fc7b38fe3204236742b3856901c2306481bc4df04794086304860518313f8e19d8fa985de3ea27b3c88b170a2af453c8a2f06760bbc3ee85530aaa21bc107830d1cca038406f8565071a075460c869f0a4614ac26b852d009a2ec416b82610ff21f440fd8baf0f021d72609cf470676304c3f389d913ae278462d8e2d103a3d9c39b8bab176a1e043fc8baf1b621e345d8902117593d9e41083c5078e3d0c40e897b18ea0bbc2a885f320623d3c4be85e30ace15a434c800b010e1d5c26c80e112a5304e7a3833b17261f9c4eb8c5b103a304c7adc7371711304e3c087f9171a36c43c68fe3171511ae2358b93176a2fac3248f5b104240c46094f5b8be615444fe89671b3a304e57e85b912a111ae177858318263d6c32486550ca62e145178a79157a2ecc7b390351812227c44d8935116a24fc80d8aef0672037c81b9039205e3674109896312d225b44988949110a0c2c1c78b5b1b4e1c0c2da8b71009610d429584930e5a107c235503981be0ce4177868f0c1218146d3838d04260c44481890b12623204683856b1aba106421d50378caa19242a9855514f228bc435820f05de160c19c80df061a1fac48585b51a0e2dc4025810b026540d61e2881f0f223daa819c20f042636d27b3c64905de08548198f67205e40e27b3d0330c921a3c81c8215157a29e4517833901be3d9c45e9034a067192417790372072085419c80df061a242c640856f086e40ca81bc68f0aca40dc81cd01b15dd40de10a8339061a242c68390359aba40ce6538b709eb73d6c7b48bb29eb720841e18f5b17222d9c8188fe115f53d6e40e8821078a0f1c17790230aa217cc81889510b723d6c3fc89931322)) (q (ReplayFast.packedGroup 6 0x432a86fc3c5078e194c6048c190ee2432a864c9fd123638e43058ef5078a0f1c17783911cca3ea4866820f1832225c1c28c0911fa194c1438891103920ee71c860b1dea20ec8648afb14b2283c868c3c5078e434241dc2ef0c9e438486f883b148d4386020803d1d362a4286fce390c160e4477a85db21ad43762278578a1b739947d490d9841e305286bc64f12360f141e382ef218641fc60c8fa9053a240c1c2888102be43562ad80c10b1d432671c860b1dea0f141e390c9174628ac53a90d18fce27646888fa918323024329907ea1930f0c86890c921a73f8453450d19fc2287a867c4490af143361778fa9061621e405d88cb02bd43261e383c51dea27f471c860b2192207483f889118323ea444289e30fce432e4028bdea0ff27f44c988cf20fe3022864c3c5078e190c329900d18122e4460c90c799223f8a861c9fd1326232c4628895119a194c83fcca903aa1a721e5c5db05de01341c8907f178a293c54c8add163a181c71c89ef13d227cc4b388e718ce38b4850833b06722fb45b58aff1f322e9c2a78ddf1ba630944ab841901c20f2c1c0837f040221bc464815f0ca2069434c43cb879606dc469c1a90d310f2e6e980e11bbe1064612854f05de0f2c15b838502be232446288b510de233408486d103aa16447ac869e87970f2c49588d3011e075474750a18c0e38e44f78cfb120e259c17783910fce399418589ed17da083406f8bd115fe406c5d3902b1bbd41fe02690a120fe430a862c2ef07220ae41bf891b120e39944f6820d0dea2ee2861cdef2175430617789ef13d2241c4ab8c6707020dfc1008759050e0194109815f01b20c3a85fc2ef072242f428489fd13f6241c661891920963ea471c83810c1e42dc4628da6a17b0bbc1c888951136232c85e8e390c1e18446d38c699f520a746348902a17b0bbc4f789e9120e319c85b8380a1772c3c177839117820cec78b89d913ae246462d837f103e1d3c855c805177941fe17783910c0e38e44f48c6718b60e041bf881f10420ae483f88dca15322245ac507f8c0e38e44f48c5b1042194c32a881f07220bbc633837f05720e044f98e2d13de241c4b385db19a6309483f8aa114ba225460488cb02be0384187856903ee41c283fc967184a208432986550c86207c15c886d120e176c177907f067242a454e8a59215542d6070830ea15330942ed90a911122ae4855c8951812232c85a50a994d23e6453a507f92ce309441086550c86207c15c886d120e0bbc732904b1f520c2c10780df2152222485548dd8ca619543038e3913de33ec48389670bb60bbc1c890ad1542297458c889b18121f9c46e836f184a057c83f806501c21b7c18790b983ee085a856c5db215942de177904b061603640af50ad8c0e38e44f7890712ce0bbc1c88cd3215a0cec5488ad518120dbc61290b582be0384859c30f0ad242c61079070984b155461250ad8c0e38e44f7896719a627cc71689e918b633ec48382ef07221f9c732904b1f520c2c5488ad5041e036483250a1809a42848568dee99fb198467e50af8cc223c469e50ada15a3f0a248cb05069e29745098aa10fca0bbc218889b1812227c487836f116a0d0406f8d9d061e15bc6e9855520e22c2c08581f7070a057c70481d3160e1a7c248812ea15b42b419c8c6d0d222b9a856c6071c7227cc71689e918b627bc473890712ce0f141e382ef07221c1c732904b1f520c2c10780d901be42bc8568aad14d24192857c64f0a9e163c7a1803d20c942b68548f99215729d455c9064a1532a7452c9064a1430f141e383c3101a0db48508b0f1542297458c8b050c0e38e44f789e913e633ec62d8e2d0fce305c19b8ae109fe193c853cfdd161542861e283c70bb6428453e8a3315822f04852c33b0fce428e19d82ef072227644eb8cc31a22246471c8fe31cca412c18584e9041e03642b28da7112621bc49888c511ea1b640af8287070942861e283c7078620341b686071c7227a44f98c5b1c5a427419b833b06722a4456a8b6715f6427c27fc699103a1a540e784ff0812103444d82ab119a0f040bb81d4a13f0f0c3278fdd174542763038e3913e638b44f48c5b13de33ec4838967078a0f1c17783911cca412c7d487070616083c06c87e715222b54832c2030863194c8324203913610c4604404d840601343fd8b36a1373c9c34a50998d9a2cc284bcb330f0e2cba84acb310f0a2cca849c89b1812408484990711931424e06e80d70863369c218886aa1231b44367886aa11f193c82b404d840601343fd8bc2a10f1e345de461589ca15aa0ffcbbf0f0a2ef2026c2030c2a421c58d8bef009a2bf40ff8b68a11b40846ce90718aa6155443541ffa0e207fa844c0c1021541c606f833914962b6454a82ef0bb6305c4ec8d1120963ea4186820f20ea41c41e383c520de1e3c8214f6f84120a4a16ac3c71edd013658d804d06760b52444c5b9201501362ed8b1b009a0b567ca8bea83ff31b45f5404d96d21f9c4ec8d110246292c56c8a95211639945258ad90fce27646888fa9152a048c84582b3078a0f1c4eb8c5b13c238b482588ff0ca63024810889b1b4e2224837834d0786277c66e8c7505de0e2c844897d080e07fc16a82610ace10d4026508b8fce27646888fa92096278471689d718b6083c83a9071078e0f1440d88fea113153c5d287dd0fce) (ReplayFast.packedGroup 6 0x31a2885cab5144e176c5c8833b0fce3d86177839113b2275c6618d111232316c71c8ef5070220843058655219904a61e5804d02522c147b08c6d163144264f98e2d0d313d7e3058f5e9ec3176c77c8337067a2c2457090f3160a297455083c5078e0f0c406836d220627bc4f489f311ce316c716881d09fe182c3068fdd1616346e8848d1b0a0e07542c9858b119a156c7b05109878a0f1c44a887b11a225740ea869d0f8a14c424685930b16031416a510396122b848798a5d14262a8417783911c723bd43059109103a27f4500890711ce38b47ee8b0b1d1e22ac60c82a122053a3e45988cf18120754747510994ba284c5508891220f201458a51058a0e44062c9858b018a0422879c6430c9e40345854ef994ba284c55083c5078e0bbc1c890f30fce27644eb89e11986344448c8c5b1a0e38e477a8e650616182c15080d51df2306443c8da7112e207460488cb11ea26e4448878902be1dfc1c28211050d43ce52e8a1315420e443f389d913ae27846618d1118b638b471c8ef51cca182c150910082530f2c02681291a6a43ca881c30f01ca02e605c855b0b1d440660c8cd518113a3e34e8e8f09f6156c0848592a1ff034c2bd50fd85ca1f6a87bc78d17ad43ce026836d079604a419d8b9106722bec4d58b6715aa2a4419b83c5078e0f0c1778391101a435c48388e721c627a44f98c5b1c5a13fc2f8860b0c1a43aa871c33b06722e4486b88e7120e2bec4d583c5078e0bbc1c88e391dea17c430590eb131e316c871881ca1d70ce419d8afb15aa2a445238b9121e6170c5be90f71156306487590fb84260c3a87bc8cf18120754292869ca1e70cec87790f181a6439612e830ea1c72b545488a47078a0f1c87150d795f626ac56a8a91148e0f141e389ef13fa43924d5c6430c9e40345d14129825220ea3a1ca6914da0d3c67c4129825214ae6368aac8253176c094874304be31b4534425f87220bbc483830b1dde399410789ed1f521c1c3f283c5078e097c4f489f318ce316c7168693103a14ac8668da7070a23d487b889a8a5720741e283c705de0e4430584310d2a023c6048f270a5626ac87890468d270f141e382ef0722194c879425f87220bbc483830b01aa3bbc4f68fa91cca1c1c1e283c71c72182c8668da7112e436c44d89b90ca6097c1c289211406207444887890efd097e48387071dde182c6d3889b0ca623d443c88b7041e22fc480828712ae22443aa8559083a207408589ff0a161a4c12f8134983f0d3c7044743920e0e44177830b0fca176c60f89f31c5a41fc3a1860d03021a64321864f21f241864a88d198b5617145764743983e27cc71689e918b6319c4838fa905de1c1c1e283c70e86335632984311952182c7bd869c8e870e444838e65041e27b4177830b1f521c1c44a808f181222bc46889ab1832411c07281d50c1602fc34f89571e4e14ac3698742983f0e444838e65041e0bbc1858fa90e0e0f141e38e391dea182c8668da7183221e447a88cf115e07540728007017e226c4ab865312020e1448f89211c5a280c68c49018ea60a1a094c5db1236264c4f789fd1c7217c487689091206242c66e88811a0e41840948041007a00ec5388133026a034c3478e6f0b2629d2094c2d71c72182c1c88ef50bb63be409442d7805a00ac0008132825320744408e390c163bd41e283c70bb622448448ca90a0e1e2434e90c3078a0f1c1e1839105ae084c14f8f8719aa164c0818129183e098216bc2ef1b4e225c44988c5120226e416b877f042a3e1c66a85930b160414094855902be098443781fb0709430e4028b8ca1130f141e388951812232c87d4ef9878a0f1c17786530c9e1a3c44a8c091046232c45b8c19053a0e140af90891df14186830907f94d229c47cd8a58a0c3176c876890313de38e430583911dea27f448d83c5078e430c830907f103a435c87d8a0f1f36287a87dce390c160e4477a83c5078e0bbc60c8891053a1dec1c2815f018e003400789310dfe1b7286bc5db144e2d5c57590d71f322e0a830c3c5078e194c3278c0921f630643b8880520c22d8a87dca0f143e3e6451550f995d622245c150ed93de38e430585f107223bd44fe891b078a0f1c17787071cca3ea418590c9219a083c6d380d314e20e1447a8e6f050e29d43a78dca907720ec4f78cfb21da1f9c56a50ed907627bc48389f31c5a27a462d8c6719f6239c4a390eca1ef1e3c14350ed87220bbc18587e716ce43b43068eef03022bec34c90f5869a427a876c7e70722399410782ef06163ea438385db21ea17c430590eca1eb2a441e283c705de0e4421890f3981230643b79046a1e31e343a1483b9c723bd42f8860b21d220ec483894711ce33ec87650ef8af62e42876d0e905de1c1c7d48879115e0e4418580d3183227b41e283c70fce2e445488bcd1812194c2bd857f085a113c5be852521d6035402590db08b6124a875cb9101ca2bec05f80b90b5a163c5d150e985de0e4456a8ab50e6e2b143f389d91a220c2c069857f089e437e3a08ab090770bbc41d90df005a00ac000870721cf242c6838132a1bf20ec4fe891b1c72182c1c88ef5078a0f1c2ed82ef21be00f4004803b15221f9c4ec89e11a22341c7d490cd026a225c1c2868f11fa20743a78286a1bf176c864888513c627f471c860b1dea0f141e387e721be439640e90e39122))) (q (q (ReplayFast.packedGroup 6 0x27a44f98b05120e239c67d892f18b638b4732830b103a1f9c58c834f07962c247d387ef15c216ac34c8b0b024a3cea1e5c55101b2255c2f181f90795097e094804d04be419289cc9d913ae246462d83810bba2082832cb5d18da3fb65d48bc10e6e2ee47f69064a0ff246465f5065970e17f471c89ef19f63c5a12fc129009a097c8988a2f157a3d843f38bb322622af453c8a2f209e41942b1907f15de443c899c82113f6330c0d2507fa26241fc4f48c5b10da406c5cb507fa262158c0d2425fa266097c44289f51c7217dc7b4425fa0ca44cc1e283c705de0e443838e651f520c2c107825f0bee192471c89ef13d227cc473892f18b638b483f911101aa19247a18699226a049402085931f0e29d283fce3913e638b44f48c5b0ac641fc7a9cf4308621a6444d81811ea5097e2b18a79157a43b47d3825f15dd44ce1e283c707860bbc1c8880d06da32442fb8e3913de27a44f9890719f624bc62d8e2d0e0e39947d4830b041e1f9c5488ad5226644de88880d5226b192421886951812306443584d70aba178a899cb6715aa2a443248afb069a13fa648cbb3198a2af453c8a2f19223c24864506585de0e448329131145e29e455e8b850c0e38e44f48c6718b60dfc40f88210a120ae432a90bca26317dc324912f9c7224a44104c358c0e38e44f789e919f6316c3f38c3510414196896902305de0e443038e3913de27a44f98907125e316c71687071cca412c7d4830b041e036483286490aa220742f189570a061d5c210912f002712e44aa806b14a6004a897c4d70d29419606c86071c7227cc71689e918b627bc4b383c5078e29e455e9064a25b42745c28b91224f17dc89443cb8a0610846054129879604a458e8b95224e44ae19d833922562fb2060c1ad0182057a895cfa715fd44a66628e38a24f0f2c094804d163a3e6c892cfc517d9448e4028be2a24306cc0d48134a18b149422f84929ffb06bc8664f9b998a38e42f88c9107222e5439b8bd105de0c2c069857f089e3ff265fc0bb017e0e144be82b7120104a61e585db009a04a45878b87197e338c19d833917823e6c5ae4ce3958228cc53e82ef0722447c4f789e9120e319c62d830b0702207c410850902f602ec86281b119c5447e17783911c7213a4634898b02fe06241c08fc38616241c48d4cbf970e2d7465f833b06722f047cdcf9b15e132fe5ae83c711b231b45e0498b8c2621e44c448d9998a0e4439b8ac114660bbc71c8f09123611ac0c4875999220c2a235c4e905de0e44309898513162624462806b1f520a743b88903070a057c006800f018e1cac46c893082530f2c2ed82ef009a0e44094875916122a84509846b197e20844fe89fb120e330c48c8e391dea0e041bf860b053a224c45688e1222e3f0c58c5117867a445a88ec01d1331445e14e911b01ca0c3c0fb9116a237003405d830f222f1bb410b4cbf866e193c58590f3197e2c62879c33d21e62b82235ca1315420bbc1c8904f08d620844fe89fb120e330c48c8e65061638e41c0837f053607dc05d860b1126225c43c88e111fa232c10b815f0ed24456044828688d7413c52e8aa105de0e4432a8653222a27bc4f4890718ce316c185838106fe207c05d846aa22b193c58586530caa413c52e8a1315420e4471c860b20f61f9c7c38b18a0f70bbc4ec89d71a22246462d8e6506fe207c150907a8eb30bbc1c891170eb20cdc19d8339135620844fe89fb1402241c47389191c5a0e041bf8cc30bb60bbc1c88e391dea182c14e8e6d20fe2544889c5c51a323d0c50791149cdb176c5238a9115aa2d9c57d889310f222b44658e6d22262e8a736cad7201a3f7433d867707aa39b2830c01d139126ae3279061114f26ac57d4759a22e176c1778391209e43a40d289ef13d2241c6338c5b0e0e39947d4830b07020dfc436881f1042083c05d82b90caa057c46488cb115a23ec07282870eb2255c453800b221e3e1c55c41a5a09e0bbc1c88e390c1631a4739882113fa27ec50088bf120e246471687071cca0c2c1c0837f041e02ec7a18c191126225c0d2510d92320e02739ce390d1e193c32185f105de0e4488e910d014e2ae48068e6f187a2a7406981031ce604d2886ce390d1e193c32a8643072231a4305904f05de443443c8007007a00ec53a88cb201a057c52c8381026a22fc48d504f85de0e4482741a5a19a256c45688fd034943a62ed82ef072243a44f789e9117e241c6338c5b0e0e39947d4830b07020dfc436881f1042083c05d82b90caa057c46488cb115a22d447d80e502160a1c3ac8957114e002c88780a9014e04d2874c5db05de0e4471c85f10c1631a4874911b104227f44fd8a01117e241c48c8e2d0e0e3994185838106fe30646d38879041e02ec866895b11ea22bc0d2c089011606b40d280e5050e1d8c34e8135009614c288dce390722190c327868f223644764118a2b201a283a88dcf61221a44663f38a90a22f408c88551159b4e21e444988c5115e444e86a80e502be0c3c0d6820f0b26163c20e886ea09f3bd44f789e9120e319c82751119dea21c4777510f8ca619541778391221a27bc4f4890718ce316c185838106fe207c06a846aa21b194c32a82ef072238e43058c691832225c60489b9221a207c4fe89fb120e24648668380a21b0bbc1c8879105721e2c1bf877f1236241c4f64c6985de) (ReplayFast.packedGroup 6 0x9ee19c8821078a0f1c40e82ef01be44ac8348beb148e2a445b3885117ca1e244e1836f1e520e341098fa9205e240c2aa907118ce09ec1c2806502bd3ca65488a470672037c89581231e52264c4b38907211a4496107830ca0d30ce406f912b182e424c4f08e2d086140462ed82ef0caa194c8928aa11426297458c8b09067a305c06f89d918ea34442b7904b06160c34216838d041a404440f90690df22c42808c6532022270a892d1251c6d3386177838f19c1449619c85db01be44ac892881f20ea2fac5b3885117ca176c19c80df225641d43c290caa0eb037c19c86530caa0bbc60b909313b202146889075061944ae05680a9014e1a7c09b88bf132544961e286530caa422c849c0df06720bbc60b90c713b2278463a8d111a0e1c24186820f212600f401d813280c301340308b1b163244945828851162e36c4883512595c2190c3278b0b022e167c2db8b070e763f3e58b8851160921fe3278b0b07863f845824061809a018443f8b9316ae21444028fce90ff449456a887f1e8544967d1906d97d62d9c4288be51b62432a7d1c821078a0f1c19d90c71e663eac4ec89e11a2238b438488ff0d321a5454a8a6903aa21444678a8d0a5a3062030c0611c6f1fec5c94061809a018440f906d015a02a456a869f10ff21fc7d5406180c23e8c05680a91c6d43d68058afaa0db41b467d8fab0c9e2e8c57d8643022e16945f58b6710a235e45f2506da0da3ccc845c7fb17d541b62ed906d15f6283c52c8068a0db264c32785db20da2e8c5158a7500d141b632986550c86176c08b859f0b6e0acc5f58a9116ce2df44288be50f1614bc44d906c85670cec7d589d91a221c24034874114d901a619d908b056501867d1806900c13e8e67d8fab16ce43d457d40698c9e3ccc57d806917453cce19d87e7185e412a034c3c31fba0cdc1a68fa280c3264c3278f3300c201a48928ba314ea0cec86851258c86431c5488b6715f6045c2cf834d0b6e4492863c33b218d44964c983c50ca6195444d88cd03aa1a7c892833b17d62df42978be510a22d9a892c06900c2434484f4f33878a193c32986551e662e945158a7516b2214444d9125174108f6793823c9e673ccc018802d148e15bc19d8c790e113cce1e286530caa3ccc19b8fa3069a2964755889b224b3c9c836c8cd04793e8e40d86530caa190c8368b669e670f0c7998fdd14b13cce1e283c30ca6195444d88cd03aa1a7c7938fdd1d572bf4573885115f137be1c9829d06fd270e1e383c5181104a634c869503aa138c7bc404d82523e8c026412b867e1f9a026c129009a04ac59c44ff90420f141e388110d2a10c41c984e3183504ae59a812b164a2c0412fc7370e822cb45fb8b2282572cac580812b165237bc2a886490c0e2a945308a17138613fc4fe89fb1402259c661897b1c5a20442f285e3072a056c0ac837504be255a4e1c5510c92181c19f87e71932276406e8cc31f5a0e4c40844ff8c92208459083c5078e2a945308ae31e9e0d344c88cc31d5504ae6f7812b066e2cac3038aa5142e2c0479b833f15c613fc79989fd13f628044b388e7198638b4408872b0e820e4c1ca8b2f164640ec593864f0a9e270a799cae3165621b44108b270c86045c2cf85b71e654286275854689ff2b8c3038aa514c220341b683c3078e0f1475589e913e6316c71684ff0e561d043278b2f164640ec5934eab87862b8c30388110716102420381e3154e286439b873d0e822cb45998b2305ca3aaa832caa70036007c00e89a882572c040958def9f462cd24e1cddf0b1e1a64273887911a2069c0ea49538a0e0b52095cb2b0c0e2a945308a170fce27644eb89e11986316c716881108620e4c1ca8953103e208432a812b1812023c60c89c30eea1dbc395879682571e440954953954a298450b83c7078a302460c876f025720145984129809a04a40958952935712b42f14953963a254c5ca912b1e4638e44f78cfb0fce44924a9cf231c7227cc71689e9125e27bc4b38bb71532293c5e282ef2142154419d833912ae2fb457f90650bc617940ab815b02b2097e21086990d2a075427c88cd12a61b6c434412b82520db4026880d04be0cdc4d58b0f1542297458685f70c9244c471c83c3078e0f144f789e913e62c144b388e718b638b46f78b09225e2c647d38ae10fde16ac34c8b0b02563cea897cb05161e2c343248a5d15420cdc19e84fe9bdf192419b85511b3a13fa4d5c25f0252013419d8339135644bc5d48bc115e23e9c8328b87104217f46f7513b998638e2897d13117662bbc89d90651dce44ba6f7c9291c7126ae12f833b135637bc5e049ab84be0cdc3f689aaa2773e9c57749ab84be0cdc19d8339009a04a489d89ab078a0f1c1e1836d101a3cbc5488ad516ce38e44f489f318b638b427f513b878a0f1c1e1836d101a0f2c7738e3913de27a44f9892f18b638b489d8649103a44f455a8a7109fe2d5a89ec64912ce0f1c177855112ae178c2f285030eae10840ab89538ace1a6434a84df12a544ee53c8abd16b62bbc27f9065a0363cc2773c6071dcd0f2e1e283c705de2e445d98f2f15222b542a886491c7227bc4f489f312ae24bc62d8e2d0bc6179440e85030eae10840ab887b112a255446884b903aa135c34d425f82520bbc026839104be2c3c5508a1314ba2c342fb8649226238e41e383c513de)) (q (ReplayFast.packedGroup 6 0x41b62978df5030a1a72807c73f14fe2fdc5be47c593fa138619d8f0880c301842708bc3161e1f143fd8f310c86403a820c04b1aba04d406a810aa06f2efc4288b5c8f8b1f140264ff982ae17927fbc5e509b617aa543c89f116a3b4c88044e1809a41cc2708a8717d530461778d1112f60c3c072800f02b612e42f54a8796ce21445f288ff9b623e7a270d07300c2158c02688ff152a2b645258b1b10be2a1c57e834d182240345d2909309c1304657e8b1b10420f0c81b8afd10420f0c2b185db09c23f745d244e186762b6454a8821078a0f1c40e87e7218e27644eb89e11a222204716907909c2075446688b1220a226a543c8ff163641cc0308563150e3fdc5da874121c230445d24ff7a0822c6c19d8c1713b23444670856313c238b486385db09c2275c4408821103a3fe419d8d1114962b6454a878105de20145f0878f13861c4422c8593024a44947ab4a8791fe2c6c8398a870d0230467fb8ff8950f23fc58d9073103a2a1c33d86771ff22b6c52687810e26094c12a9050950f23fc58d833b182e27646888ce1218e41cc41083c7103a01841778ff906762b6c5258a4d15b22a543c0880517c23e047c58bcf1a9e1c4c388825304aa146c5438c1120a207140684f8b8f1e3e2a7c0c0d3061a083410a86f5179d23fe839804d11fe2c144288b171b623e0281bcfdd0d0123fe39e88fe9f473c9c81b4eab9fc2296247fc04d00c241cc47f8fa310420f0c755906d0ff61a048978fdd069a2ab450f9093867620841e283c71f5627644f08cfb1a2238b483c90d10bea1a642188e3e9f470cec41083c5182e431c4ec89e11a2225ec716870919c23d0c39e906d0ff644bc7d189c3183217d434a84d70bc6179c1b98f75041e39927d1c68109ee34f434381c90e823e8c1838bd510a22d827b2c2550e313d5e082886b0ab225f473dc41f0b1523fe19d9073104201842b182ef009a1fec73d873d11fe44bc3f3855713b2275c4f0897d1a2225ec4408e2d1eae1c242c5858f042a3d9273dc04d0e7a44bc73d87411f4539ee41081230786158c24390e1212616a47288e7b0b3a167c239846f023e047478c913d10a22abc1b5801d227f093c196513d8e562f52897cb5b10a22ec2870cc1713c238b47a189d7110227644bd8d1110420f1c40e82ef0aae25f42c58f570d9e434e3858c56a16f063c06680faa1272d644288ba085670acc3f3507990420f141e382ef071e3bb47a9830aa0e741cc6a38beaa0e7193c321806120e641068208b1aa0e7192483990758ff62c32839c649009a1fec5ad88510e7a2ec2836ca8d10a229a2810c8b102153e8e5aa885116f53ca68068ab891ff3aac47f88511e513bb61778eec9efb40345774f4f95ce3ca68068b5891ff3aac13dd00d17410186026806117862f0413d87c596ba21445df8db11ef909ee5c38b0f158228cc53e82ef0ff62ea432e865f1e66431c7d5827b13b217ec2ee89191832270c6049073103d09ee2a88b0f06762b045198a7d05de3eac83589d912fa40fc7be406185de01340308069104220741e383c504f62c6c5508a5d161a2c645848b050aa217cc4288b171b621e244e1894f11fe0cf4703427b90420f141e3881d0f8a0ce413d8b93144e2ad45388b91170a2d5c60b8851218e27644f08b8f1a2238b43c48ce11386306479385f50d2909ee410903104f62ecc304860520f11f1686988210f8a17cc3048605145e29e455e8bb306763eac67d90d08f8b20841e283c7103a0bbc3e28beb17662a4456a8b6710a22f946d88789138631de4a788ff8aa23d3c4c9899112ce255c4bd85670bc6106426c84b88f8b3eac7d182b393c238b47a140698c9219543298a2f14f22af45868bb5170a2ecc79490c71f563ccc03489e1078a270c716889516b64084468885103aa2ec4793869e80c301342ed80610566208440e83c7078a23fc58d8aa11426297458c8b09160a18244288b170f1230241b790210f8a0cf460b8c2f20d91f1640e878716262a8441083c5078e29743c4889511a22c143c083c315c207541a68fdd1616153c3e287110d3a116463b506d871a0bbc3f38e65216e276414d8919070923fe41083c5078e207447f833920da2e4c5138ab514e22e445ab8c17218e21444ec8b8f1a221e246709075181141b6304860520da41e606f833910420f141e3881d05de305c86389d913c231d46888e2d0e120c347a18215041e424c44b80871a7a1e3c819907891ff23fc869cb9317222d5c42890698e7a2e3a776c38f1dd938de0ea8f270d3923fe304906d10420f141e383c30676431c7d589d913c2344471687091e8623fc8708a5921a629d2159c2b30ff62c6a159c2b320d238da846c9c320eb13a460c506986721a3c06f9069014e2b5409b8d091f5541a62ed8f2921150ace1598e36a05f23dc14342b38c9e190c84582b3153a2ae408b859f0b6e437a159c64f0ca6190c2ed833b218e3eac4ec8d110e124084817806914b229d408b859f0b6e0aca817c9c320231fec54a4f298ca6195484983c520e901a619d8fab13b23444384806880c3176c177804d00c2404441083c7078a3ca458d8aa11426297458c8b09160a0cf460b80df10a227644f08b171a2238b4825830b0d2a0e347934f2990420f141e3833904f62e4c5138ab514e22e445ab8c17218e21444ec89e1171e34447168ce12135) (q (ReplayFast.packedGroup 6 0x1e041e283c70fe2171454e8a8715e943ae3b98b74a1d320145e950e3903a1e2441083c5078e264c4f78ef50f863d0c71f869ca1af1dcc5e350c995f243162e287f0a17720145ee46f78bb6018402688570ac629341c882ef0672444437b89fd13f628044838cc3123238b4621870706163ea471c81a5041e034c06a85f10c160f1c1e28e6f1e8643346d3838511ea2404143897d0ec62a345d0855921b51bde2ed8061009a215c52686f7217637f453a50bb80c2293402688570bb61bdc40e901f0f1236c419c88210ac60d3c53b88bf120e0b5c63b9089996e2ae280fcdfd17411bde1a78cf90dee2a347efc73f14d91bde19c8821103a33e42b186f71b621e2453b88bf120e0b5c63b873f156131de19c8c43041e3ea41c882ef06160f141e3911113863c9c7f690470c163f7c48f4a77878a0f1c17783392222264c4f78f431c72226c876860b0eee242c6d38d0705ad1bde19c82ef1042207467c87810722290c5688b7b009629dc483894711ce1cb462189ed06162f54106820f1796035438886f708b210b42c590c50ab221fa53bcad11486246c4f790c91212240c53b894921121bcc21690c4949b01840268a4d163621345824c35829e05440ca81ee949b01840268c3518ee2e4c5268b68a01f0d5448b4a4d90ae2f9c526900f15fa407c85cc36720e542c60819056a15b116484fc54f0b15403e4fe890712ce292c56c8a9505de0ce406f8ce1061a083410a900f20562f3a526ca4d0c9e2e9442b8be7069e382480f509d8e362f62526c85717ce208440e83c3069e1e043c38bd9203e2b6c52687110e2611c423a825304aa273c83dd051206304641974c77909a21243fd8b6505de2d5c5ad86490aa217cc63b89fd13f6255c4bd85e30ea23d8a63bc5f30c9229a455682ef104220746d883c7078a40c43c48c77181141ce2e687f09c43045c2dc8e20a0db17347bb504f883e11a20eac52f0d3a41b40ea503791122e827b0c5b5181d30d67b08b6900c23d8461a804ca03f1cfc5bf4fed867233847d48c189f9f2b9c7dcc5c51eef0d543f84f61809a0184424884d16ca3ee45b28bf71df32d7c3b08f629d3f143c2a54e6d8c922d6a68dc2ef071a43ea61ac857069e2f9c39f8cf916fd23662e090dc914f36c47b1483b8b5630f42ce83cb823a16ac7378579216e03ec21285ef00ee201428a84ce80d31fec5b4406180c201a458c8bc110760cdc19c88a7172223645d983cb226123665e086071c7227cc71689e918b6319c4f7890712ce0e4417788d91042207c1c0837f0a12195415c90ac91b32bec56a8a91148e2f0417783c7078a427c7a98431061e15a485889c2914f01a458c806110760ce45e08391114e23647978e3913de27a44f9890718b630d246cc0691632018441d8bc10672229c2b1833707220bbc46c89fd13f6241c4738cc3123238e477a860b1a3637bc73683809a3701a40308b19107623644fd8cc31782158c87148d980d22c64030883b17820ce4453839111b238e44f789f3120e30d67168821078a0f1c54882ef1ea60c3c46ec20d042a1bd45e648d980d2018458c883b067217c45e0860d0c16229c41083c5078e158c1c882ef21c6435c4f9890711ce38b4875483b97822c641c882ef11b220ec5c88c350c0e38e44f48c6718b60e041bf881f11ba208246ccad51522291c5e08b1907220bbc74f8bb31e5e19248988e39078e0f144f789e913e6241c4978c5b1c5a310c1858fa9041e44dc7a9487f90d6270a034c06100d229f45198ac1161e0cec7f685db10fe2e1c78b90bb078e0f14851487f8ac60cec2ed8ce3078e2362034c04d00c2203442e87bf07220bbc034833b067a2a8452e8ae11a362c243038e3913de27a44f9890718ce316c7168ef90c922c3443f881f07020dfc46ec2b911b9346e034833d06762974550804d00c2203442e87bf072243cc68d8b0d0bee38e44f789e913e6241c6338c5b1ec1346e2b1833b14262a8419e833707220bbc68d89fd13f6241c66189191c723bd43058f771bde0e041bf8893115a238488b4f778ac60f0c1e383c52205346e19d90f3067a297455083370f7e0e4468d8e3913de27a44f9890718ce3d867168ef990420f141e382ef08621a5434c8f531386226c18788df119a25640ea806500ce05e429883850e6a42e268dc821078a0f1c1e1881d0ac62b8452e8aa10c1618347ee8b0b220627bc4f988e71c5a346a034c8e900c201a477c912716193be652e8a131542176c77c88210a1219543f3904f072227646618e390c1641ea034c061192201a441d913122162e12648c607225120ee896909d107501a603080690c923a7c64887e7145e2af47b04e9f8ac620ec8278563107643a2034c563104220ec8938c9080c301340308bc3161e2f0439e903680c33f3c02680611eee2e445f589fb12f60bbc80f8069176615442f98e9f12f9407e02680611f9e3ddc845500f8ade15ac30290329eef27f467d907313fa33ec1778fab16121f9c79b8851162e1cbc3fd8069161a3ddc2a885f3203e2c2a7e7cfcf201e2faa7fcc5f91ff1441660c8da7181221a43c484b10a1543865ef86cd179943465e687f90ec22f7a7bcc6990d2a069c0ea852d1ef1403e0268b6710a22f948078b189f9f01844fe8cfb1f9e41ce7d58b1a9f9f01348398fcf0e761cbc583909397ee2c42839c7c500c1) (ReplayFast.packedGroup 6 0x38e44f98e2d1bea33e4583483b962e17dc11ecb0d03031d8c8834065949a0e4403082ef009a06040329131047a215c41d8b570c0e38e44f48c6718b60e04410886d0a12207c0d88643199920ee1c882ef10762d5a11ed131072208f443886430caa194c3278e370c0e38e44f48c5b103e333666a8ccd1e4f0bbc4f48c6706fe0ae41c089ef120e1a3c0478895181223f446590c10aaa41c40af820f216938de11e88710c9e190c87c4871904227ec6618e390c0e3b9c1e5cb8f0ec6430a11ed13107220bbc11e8821079620ee30381790c1721c471c43cb86720f2c17791112262289c538910e847b0ce41e582ef22220e444fe89fb120e330c48c868f02f2310c7d48e3907020dfc5c7820f0c161d8c44b90cd11fa4452032c39105de0f1c1e2806516ae287c5568a690c0e38e44f789e913e6259c4838c5b1c5a05e45738431138642cc7a986430c9e42a20bcc3391b25019642b80650c86193c0bc883b21f2333411e8cd594b2222453a4ccd953a222455c423d8c86193c66a82ef072238e44f7890712ce194c4e18ccd0eee0bbc71c8391078e038432983c5112a23444f789070d1e27cc716823c99ab40dc57c4ccd8d1e42ca41dc60721f105e61c882ef06720f2c0bc8a710c0e037c71c86f790e20c2a1e5cab50c0e037c895417985de0ce48888649072205e471c89ef13d2241c633868f18860c2c7d486f682f30bbc19c91110ca6182c3038a271d562e3a032c3cb069e38dc41d89f31c5a3df441d89f31c5a3c9c4f48c5b103a27bc4738907078a0f1c0bc80651a363d4c1e18607171e2bac3c489c311563f7407280b9170505e641d89f31c5a3c9c4f48c5b103a0bbc1c889ef120e1a3c6338ccd02f2335407090e499ab0bbc1c889070d1e0f141e38cd51c7e1a620bcc81d05de1a3c1e283c7171e36c43c489c3112a23dc4688fa302f21f0c34d4ccd8c1a333271bc83b13e638b479389e918b627bc4838fa91c6e3df65388a59151a181c6fa907314d93c9e55a86071e4d38de1c882ef120e0c2c3479079103a0f141e38f53199b182c3038faf0f122e3a41dc3c5078e38e477a860b0c0e289c55a8a71171e1ddc7d788790f12234440e8a011c5a38da1e5c3c5078e0e44177833922220f2c4f789e913e6241c633892f18b638b43478c4306163ea440e820f01be035455a8a71171e36c43c489c31f5e411c300913487970bbc19c9111078a0e4471c860b0c0e17dc5138ab514e22e3c3b187771f5e225c3c488fd103a27f44fd8907123206966218ffd21c5060652680610302069432186490c9e2d6c5ac85ab201a167457383cb067217c471c89ef120e33320d2cfcf0ac60ce40d2913122650696177833922220e441e383c5143e2ab4534883b16b617dc0d28e3890770ce441d4e7b8ab2162a739c6f316bd20ee41d8ccd988627b41068a778dea2d7a41dc903199a29a45568a1f078a0f1c44289f5112207564028b6283030184526804d10ae0604321864903aa3cc45d88f7d0c922af453c8a2f0ca60bbc19c9111221e39ec4e189ef120e09ee3ba8fec83ab215c0ea864f0c8609ec3b18743187a045c4028af69047350c2be4743900a2e7a349c77315e51a3e016802f061d09ee13d8af883ab1954324885707220bbc19c911103aa1a3c73989ef13d2241c633830b18863ea41c0837f01aa083c0af88cb11f6316c40f878b0f0a0a1a347c33905de44441c8834f0d1e38e44f789e9120e319c383830b18863ea410786930e7e1d0a349c64f0c924224349468f85de0ce488881230c9e194c32183910be2182c347882314ee3aac41d8a749d571ddc7d74a7790762ae237bc20f0d250f2e1e58c3c83ab193c80f4181949a018402681810dee0d3c0ea89fb198638e42fb90c515dd07560268061149a060437b882107860754020803d14f23aac2fb8a751c72155c4f788e70b29075653b881d0f1220841e283c71b6201845268181009a1bdc1a783911cf627bc4f489f3120e319c71681d51e4e270c47b869902f238fa793c0ad01521a6a62bc821078e315c16a859483ab39ec4f98e2d078a0f1c2fb8abd19f222545b888d103a939ee71c8ef50c1617dc3bb8a2f157a3eba53bc04d00c229340c086f710ae2be4533c5c506ce1fc237bc85707220bbc19c91110dee29dc4fe89fb120e239c661830b0e0e38e406980d50be2182c2fb8e6f14f22af453390db0ab239ec4ab4a778ac6208440e8db10f1229dc53c87430bee31de6fa8e251c7129de1e283c705de0ce48888a77117e241c16b8fa91e4e31dc2fb8e8f9c72389434a4c77957a31da53bc9ef14ee2a1e2fb8e388def0bbc19c911107222a345218ad1176217dc8988e39078e0f140d2c9ef13d227cc483892f18b638b41858c431f5203541079134830301840268857149a0e4437b818113fa27ec500890711ce330c48c8e2d1c7217c48648773034a296454085c521ba3f7a0d2c3910eee38e430585f11dea176c2b182ef150e06941c0911321e215ea68cc80515992a1e1c887771c7217c43058ef505de3a3c68c8a869d1f0f141e3839105de3a3c5434f27815a3c9a747c5c51e863a3c5078c18a1930bbc57c85c5150f15ec06990e5061506061a78181218a29620c0c34f150e43220bcc06505de06040bc830f21c70e141078286a19334643f84a87869e215c8648821103a1e243c390e311ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ce2ab912f8ff62ec2896c5b3201544ae2d98e02a1f343e4026512786762d9a88bd00b16b144562d791138c564372888c5bb221f185c86e50fb8b5e303a87cc7cd10a63e365b3873d16c91f365f5873d17cd01360268f9b02521f3442b8b208f9b04a47c6880d1f362ce45958b01009a218459987cd0c9e2c9c60f873f1645426e3bb907b0eea369a83dc60d1f470e54408443d887a24dc44947cd9f362ce45808b2b1f1a04a4026880d10c22ccc39f87cc9eab264c7278f5f1b4d1f3659187cd104227f45008e2d069e33e48398b2515c6181c34c8e631c122c9a731c8e712ce398c82b47cd954a298450b83c3078e0f141a787cd103a27ec5008cc31c5a1ddc7aa860719f22c927aac811072a426a3e6caa714321e043c38b2f0e261c44129825508e211d483d804684bf27f4500896711ce38b46e98f5520ad04a67c6880d1f362ce4595804d10be217409486430c9e2c9c7d18b3482531f3459a8b01104227f44fd8a0119f6330c716874116462cd45528a1716562c043958b2f21f21e8c3d0825f20ca2c940d186070fce204419f8393072a04a287ccb01166a1cac59787e7067e2b8c389871104aa11d474390648f9b2cd459587cd0c86193c5938fa3954e2c043a0872b16462cbc23b8d751b9a169408e89a88f9b2cd458087410f9a2c8a76bc3c5078e21ec7d789c50ee21e5a3e6c3c3166a2cac5808fa30f021f3440e825f13fa27ec5008b2519f6330c71686070fce204434c833707163b5a7d1cb01166a1cac5978737165a0f0c5528a61142e286459587130e22094c12a847108ea27e48328119065e0cdc3f389d913ae278467d8cc318b638b472784ff0c0e2fdc5924f8d9f36013459b8f8d109a2c827c8c1090b1d3e367cd8b35166e2c040268f8d1f362cd45958b39009a2c8459b885116663e8c3f389d718b636c47c84f8d9e6e21447c64fa38ff619245944f9b809a01847cd8fa2a0571dcc5e84f9b963a3e6c5f6902b16d6215c5f4833915fe0cdc83990f8a067389434d502b963a40ac5e889ed110a27d471c8a97100a3c8a815cb1d1f362fb4815888513ea40cc71c50e384421bd2819cb1d178a181c5ca85f116d6215c5f490330b8243e2819d0dd21f140ae58e8f9b17da2f1487d8b950c0e38e44f782ef07222c740bc8aff18860834819864321c6259c8158566a0672c743038e3913de259c8258fa907220bbc4f98e2d11ce05e456e8a4f16d6215c5f490331ef2415c5d3510b9c4a1a7a884c73f17d143ee58e90fb16d5441e36c877ea20b442471c50fb9f362fb442b90fb17d1440e716869aa1f7310c1068bf921f31cfc5c050f388ba162a878c5f10af53e6e5e2833b19223e6a7d1c061009a2fbc7d190ed909a2daa871c54f11122e9a864c30d21873f442b750c19fea159a856c42d215315442b3503395fe2b7454c8a4f1bea1a6434a8b81039e14b42db834d022e0534069830d206615a2844c6d910dd3e8e0308bef009a3e8c4288b6aa0f330bc7d5503788ba39ea458c8b110d21174880502f963a1cf45f4501f889e338a7d1c061163a2fa439e8bec99c716a42bc4c118ff62eda526c73d163920ee4d6897b0bd61f743ae4061809a0184032883b10ae2d7241dc065009a018441d8bc307222c3c5608a3314fa0bbc4308bbf149a30445c38ce31042142440f878b1f462bc41b3901f13d2319c1c081b11e4e176c48b8f30a03f1e145de8e390bfa3f0e4028ba89f470e44177833902f2240c4428c6713ea0e0471c81b10bfa42f2671cb8713f6330c71c85fd0ec642ac5d4490184022402608cc110c86338c19c8af1201a3e8a671cc110ac6338c2ed8dfd1e61333617785f10bba39bc1c080d31f8530462b18391158228cc177882113fa27ec4838cc3123238e46f7838106fe1dd43b1877302fe262c449889700d62ee42ef88ad11fa25544ab8201050e023437a820d18860ce46084a4d809a0184032883b10c22efc5e18b0f069e33345c38a4d0c86407c578903713de40bc4448907173229f45198ac1170e3aac4b3839120e61ddc5c3854f158229f44e18a3305de2dcc85985672083038421a8faea05f190c81750378c862b045198a7d1c72183c30887771f5e40be44486611731407e1e38391158228cc53e82ef067205e448588851a0e27d471c860f0c221ddc44988791f5e22d4468866103ae2e64704904116e529360328061009a20ec5268bc29ffb0bbc1c881790c1e18447d78d1b01b20b5482b4a4d85de0e445878b8714fa28cc5608fdf02f22bc48398a4c834b225c47e839105de06927efc903110a316c4fa881d1c721e24755c60f0c223aaa7e7c3c5078e270c7d78765208d3e8e7988f7d8ec642aa666c061009a019441d8861069e33345df445b878a0f1c1c882ef06723fb47778c430616270c4c58893041e0354293886f08b6441266ac773177133365878cf9149b1cfc5b9483b909a2d72248cc090f0a40ba032c061009a29341c8806510762c243038e3913de27a44f98967117e241c4738c6718b638b42489131103e33546668b0c89230bbc1e383c5160a215c58b8f7d0c8619243278b0b11122b8406f849106153df640e8df50f021e1c5838f53962634a45858e37a15a1c4266acb1710ae2c12666c785220d21c63b98b1090770194030804d160a215c1a78a4d1076193c65b8b0a90772c5c582834f1076) (ReplayFast.packedGroup 6 0x291c5488ad51f5e180c76bc8051765116e1c882ef0d1a0c2c069915308b620844fd8cc320f1116e17783910616034c621820f1f521c1c2b18ed713f627fc661873d1c722a4456a8a6f176617c477686010b02369c43c844f11ea22bc5be907f08b6039276bc3c51886083c7d482ef07220c2c2b18773103a36c43c3878921e23b5c2ab916722d2270c8b5c73d152145a639e8ad4a2cf22ac47b828722ca0e1448d891f12ae25dc36e84210bd545960ad815701c943c640e8789078a0f1c621820f1f520bbc1c8830b0e0e3bbc06a8ed70aae43c44f4892f0e7a2a4456a889f1f5e21bc30089aaa1e30bbc1c8830b01a641e68788e389daf1cf45d9495397ca254c5d08ed7171e41e419d839105de0c2c0bc80d315f2458e0f4901d869a40724a9c33b15a22a341c882ef1dae2e3c2a78fab13b2275c688888118b60c2c0bc90570172162c410895310393b5e39b8ed7179545767da8c429daf1d045fb8b7a914f117c76b4281809a0a04453915d16354586640895ea2bf07a4361515d960a456e4258c6ca2b3153c58448a7850201344538fed16d245542d887fb16b219645ad51538c2e15ea79cc0df1e71229e140804d22a62da45b28a1f155a29a48aa85cb0b7a16c42e38ae716ae2d645aa915713fa229a8abc04b0a9e037c19c82ef12ce22fc48389570ad604cc1868ce11f5210d420c810521b1455642587eaa2a70a048a8cfed009931f621b8c7ca28f4164473854f20ae255c08286db10dd195e19c80df086e195a88acc790ad543e62a88fc0a12720746d8878717a541d62e387ea9fdb21646364fe990b211562e3870285030a045828281162e2c6422a85278e762c1a22ac2811636013458b8b1908aa190c2938b0b0b5e167423b87cd8e462c4a293cb1b0cb241d222acb1705de013422a8b0b0a4e1f345844d798ce219b482847cd8b5e1fe43fd8b15161a15447e08b131a5211dc38a82d10f721856336859c8a4f44543fc8b110ec22c5222ac2ef08aa2c242a7872f16221fe458a8db113fa259c4738cfb20ae1f9c60b8103066e2b840f485c90de6053421680d30ad511563fd87f9161a2c542ab8db113fa255c366909285033e3430a90f91af21f3453d804d0a4e190c39e8a4915ae2df48a38ba308aa2e445d1914315aa2a4452382ef0ff21fec5ef8bb30cba197c2a88fe913fa27ec483905912ae24643b3904b0db61d947d78c19112621bc604815b05020e1a7f4c5510cbe19745d18ad51522291c346914b1136233441d8afb01be3fa44858c811a0e15a46ae85ff03ad3fa660487651fd9115631585a71fd235ec36186bf227a15e40f480fb09de008c22a514f81be35728a6c0b1016a359c362514b878a1e2c40f4fe98b4e3fa28a4caeb225707a41a684088a4f013439e8b7d0a4e2e8c8958bcd0ec21cf47cf5143867220ec57d512b95aa291c34687f917be36c44fe88bf120e1d9c3b2912b0b66169c57d8b910672338402580df1fda357409988cf034e075a895c7f917be36c43b287fb17660bbc4fd900512f624644fe8ad51522291c8959149172215444ab86db228644d46d38faf0eb621a40ad8386a2932b5c5248fe8a2572b5c52487fb17661fe45ef8ad51522291c2598fe91722154489a86db12ad3fa63158fe88a4f1cf45be8ad51522291c17787f90ff62f7c5d98db10f0a155c4fe89fb13fe255c48c897b200a1d9c36d87650a4e450c7d78da710d2056c8958386a2870bbc1c78157070a44ae3ad85ea8a4f149c22f84b30a1517b62f691429fdf00d401c8a290c5616022f6c0b1016a17b43644d799fde2f9241dc1e9225518567c6804d0c2a190c41d873d17d6451c5d185af1af216728a3c6590ff62eca8a2c55105de03640ad80c8a28702c405a86c6a28316ec89ec62b0af544ce020803d0b21444e3fd8abca1a31fec5c24c0f8b76444a41dc64317ca2f9c41d8ba10b5e1cac6078bd491ff1c845ea483b8cb244ba30ad0f9009a18543e682ef009a20ec39e8afb03d2172447f89fb22662e8c8688b91227a2ecc2a887f917be3f045eb8d2908ee1c5416887b90cda14e4363513d8c36199436151338e7a0bbc8998b910a9e2b545488a4712f625f447f89fd0ff21fec5ef8bb320b21b6c3b38751226944de035895ca26b17ac2f1815b02ae17ec60a50b585de0e3c85a51339f3e44cc4fd8db0948b0e2c204483b85de013409183390e7a2b5c029883b104227f44fd8967120e239c7d48ce1226a2e8c2d790d117221fec3fc8bb317be15447e08bd71a5211dc38a84a705a214e43dc483b8e7a2b545488a4706720bbc522881d13fa27ec4b3890711ce25ec7d48ce1226a2e8c8688b9102f20dcc1b887fb0ff22ecc5ef85511076179426d84b31f5d434688a90d0a26b2b545488a47067244cc5c880df1b3e153c82b830d0ad625f4082820f0832139460a51339f3e1fec5d9855712fa1b34869cbf7179929163c28f9e8f8b085487f830c8c2b2f945f386150f8a208230aca4515a60f0c30a8af903d217241a684090762322c748853f0d9118567c58d110c293e2e4ec8faa8c2b121c63a90d3174218543e2881c8c2b0cec6708fa9078e2b445218a8d05de44cc4e18faf1f162e3c06f830d041e41c430a8c989f172b445218a8d222a3ecc7c58bcaa2671e3c7d950d3878e2b441778fab13ae220462d881d2266162c4be841f21a5)) (q (ReplayFast.packedGroup 6 0x1ddc308860f0ee61d8c43c88931832232c604914b13fa27ec473895712320dfc1c0827f02be0304007859108c2235a7e7c73d13122b545488a4707220bbc32c85dd174627bc2d985a7120e2bec0bc8b9094071cf44c48ad51522291c1c882ef140627bc4f4890718ce316c7fe8381229614245c881b122863022501c73d13122b545488a4707220bbc3468e39223e18443078ffd120605e411c8afb0cc616cc5d1498995aa2a445238a0313120ce457d85c90b6616fc5be8ba31722198468d89ef12ce1ddc7558ddf2082374a7c6c0e11f5d280e32c8ba30b5e45c24c4cad51522291c1c882ef131227bc4f4890718ce310c1858fa9041e280c5c8817920962bec2d98ba30cc23f3a501c5a722de19845d14989878e2b545488a4707220bbc3468e390eee1dd44c48d1b0c22198443c8ba311a216bc2d981d716fa2bec031c0df02f2018c6ae4989a2e62e42248ccbf0e7a190c7c68989197e1cf456a8a91148e0e4417790bd0cba197c2ee89ef13d2241c6338c5b18863ea41bf914b103e083c24845dd8cbe19741c882ef1c721ddc2ee86010c060e0460c89211812280c8a550bd997e1cf456a8a91148e0e441778bb3217a27bc4f489071ffa0c2c5c880d322a542f665f873d15aa2a44523839105de1a3471c911f0eea18447fe890316ce0c2c0bc80d315f607a411c8663203a2e8a11cc39105de42fc866823922953ff61c882ef18ce316c1c0914b0a1206c485e4989997e1cf432189891f1b0ce457d900b1746196465f873d1ffa2eca12ecfaf04ba42d262bc76317bd262665f873d15aa2a445238989110a27d471c87770ec6432c5d9865d22d5262639e8b6715aa2a44321839105de1a34621830b041e034c4c489e91f1a197432c89c31746315c5c8817921c9315e56a8a47201a315a7c6cc6705de0c2c0698fa916ce0f141e38ad51522291c5d99153172205e482580d915f607a480e8ba30cc2153c4e18931208e1b6443549899f522b545488a470c860e441778e391dda1dd443c8faf131219743308613174605e487a4cbf87220bbc3468be5151a290c568833b0e6e3eac86389d913ae330c688891918b638e477684e9112e26e43bf84ad14df0dfc3a7881e895b27646618e3909d2344419d8eed12321cdc1e383c51f5e1974851846a88b70a041c882ef009a3e3422d90ef0e7a291c5488ad5095a20844fe89fb120e239c66189191c721ddc1bf83810eea05fc60c8da711662314537833915f616cc2df8ba3172232fc83cc0c120ad12b639e8ad51522291c256833915f617242d985bf16fa2e8c5c886dd8a9e0b544fe89fb11ce330c2c5845f1a350b567ef854f103a36c43c387890dba346c06c89ef05aa25ca256c73d20f212b48b9c5bb22e31cfc5be516f95aa2a448a189c2895b0e441778b91095a05e45d185b315f5450e56a8a470b7e315a877cbe5151a290c568833b0e6e3eac86389d913ae330c6888c5b1c72208440e8eed09d23ebc44b878f13721dfa872d16315f5254e1e283c70676431c7d58f33214617f47d6445b85020e44177804d12a6116c872882113fa27ec4838cc31c721dcc537833b06722b5c5d18bcd15f6450c0f4811700ae407468780d317660c3c2fe820d17f22e42537cc430e7a083437a8a6ea1cb0f0c872833706760ce45d18fdd15f543961e2839105de41e4383830b1f52034c87289fb1986246439e8e3915aa17c477687750ec606942fe90eea1cb41e440e916921c945b62f88e38a1cb1e243c3878105de1c1c39e8a9117462f5c4e18d2914f620ec62bc27b15f5116e026828112a60e44177845b06760ce45238a9115aa2bec0f48c57104227f44fd8cc3123238e43bb837f07021dd43b1817f1832369c5ef88b31dae32fe473855702b2056c4ab81090402165420f886898af116c19d8ad51522291c62b8903110a316c4fa881d1b6238e43bb878917be45ac76b4c57878e116c19d833915f62b545488ad7148e0cdc1c882ef197e2e4462b89fd13f6239c6618e390eee18443078879116e43947c8c54f01b23e4262bc54f05de20746d887870f121b7406980d902a60b5402b84871a3627bc47389570b2a107c62b4d1b9d5638e236ec9c307220bbc68d830f041e08548b38e3913de259c4ab856d08321b728b3c6110c1e3eba65fc45b06760ce457d8ad51522291c19b839105de158c8b38bb322da27ec66189191c721ddc30086031b4e21e447a88af04ba0c3c072800d197d45b62ab881d1b621e1c3c4916d01a60534081858f12e2330c71c877722d545b64e1839105de346c187820f042a45ac71c89ef13d2255c49786dd0842178a8b5c6010c063eba8b3c33b1ffb1d8c865445b87220bbc83c870706163ea422d84ad104227f44fd88e71986246439e8e3907022b545c886110c1e15942fe8da70b1e231406044ada2d63ff42ab9169095a27ec661873d1c7217f45c844ad903a1e24621820f1f520bbc1c8830b0e0e270c39e8b91209603642fe8faf10d638e425689e921e324bc2f14ffd878a3ea417787071ffa27ec66189190e7a38e456a8b910c22183c3b181a49ffb45ac8b4881d0f1236c41e283c71886083c7d482ef07220c2c38389c321e225c439e8b9120963ff48238e39124227d2878c2ef07220c2c66189191c723bb482350799206221462d89f5104220746d88e390eee1cf43c48bdf0eea) (ReplayFast.packedGroup 6 0xbbc7ef830f034a227c0478d1b13de259c473914712ae15ac2c581f9086e106423088d4834b1e2422f896483032c5c58c81a5030225441018b0914ba284c550839105de1f9c4ec8cc31a22346c185866101be2c2c2d98ae0840729745098aa105de169c2df8b0b15c2198419e8c1713b2330c6888e390eee3bbc84641818c862c5c101833d15c2402c5858659161a060458b42038d1a080c6628643078e29745098aa11c721ddc68d860f0c22198460c8b0b119e402c2cf81d715c2040c06f8c171a1204c2101c39105de2c241018b0914ba284c550868d1c721ddc3ba877312f22c443018b0d0963443c29341a596322c5c0d284b112a30cf43a1cae10b92149a258c7e71406275a0d2cb19162e069419e84b10e8627bc4f488e718b6149c40e87810f0e3d4a494c72f16211d0e52e8aa114263f7c57083c707220bbc71c87771a3617f430786110ee61e245868c19112e207445988e313fa1d0c438cb0b0cca402a3a1c8e70a9e3e444ab830f0dbb07e410b458790e22c5a258cb0916322c5c3b98b110e763f9216ac805161909762a7858f0473379c3f3420393de241c184872f041a1cec5888bf9160d06961c882ef0ee62c443e0881d13fa241c031cfb5061100ae14082ef009a1a3422d87e505aa12c40d282030b9616f42d885c700c6283c19c802a80c70bbc1c8806304720ce452c8aeb15da2ba412e86630cb2325a11cc2ef0722018c4d5825d047227bc4f4890718ce316c0bc8381103e296457681b10cb23c9a11cc39105de38e449485fd0c1e1844481817914b22bb43318238840731ac101450b87220bbc66189191c721ddc2ee83810eea05fc4c542038a16080c820839105de161c36e8203208224a44818742925338e430887770c1e225c47e83910ec617f41778c6718b63ff41bf914b00120a1a3a1c2030ee60e441778179188608344a88a768b0f022c043808d0cba42fa101d0410a160e44177868d0406161c36ec9ef13d2241c6338c5b18863ea41bf83812296207c10781b10f0a0a1c47e8fcf011d161e1c88e39223e19642ee8a71199a29d2101c65d0a1224a488f41a589620b541c882ef0d1a06942e585bd0b8e018c101833915d62964507825d1a36270c4f78967120e3aac3bb90b30eea3e32101c2ef0722018c3f2802b13560974101890b110a341c4fa8d1b007a00ec52c827b81be04ca101c3c5078e0e4417781792096310c1858fa914b2083c06c91671a3634dc101425d8cc21cfc6b841a585aa12c413d81a50b0e27bc7e7850b0eee1dd41778391120e1a3c19c86430dba198412e46dd94de254488b41a5878a41047e7850b0b0e27bc4f4890718ce412c7d487750ec63ebc32e81a48b0f38e42fe87630f8e2d8c4028b5a84f731ac16a84b10c860e44177877320823f3c28589890b0e27bc483830b01a6454c36e865d0cb2270c13d89511e9d1b763e38b5a8b0f26242858fcf20820f14321839105de1a3471c87770be21dd43b1897902ee180c7768189030a05fc481890b18ce341c1c287430cc2270c47b828703e6080449885870af615e40988a6f01d61b745af844913a129be573895190b225424c4c7c716ad1d0e3a18e6f187a032c80680fa8e871d0c5cb4979931619747d744b185aa2a345218ad1096226242e585bd15f22e3c19c839105de25e44f789e9120e319c62d8c4306163ea41bf8381103e142410780d903620ae444f808f10de23f4831497987220bbc71c860f0c2231a444b8c19137225e43bf89ed1206319c62d837f0702207c28481b1057230224bcc2ef0f92241c82c830b01b2436a3e4c91b13fa29ba36ec8591f4d12c65688a43151a0b541c882ef0d1a0f1c1e289890b9616f42d885c715f22e3c5d08b7b02f2037c33091571216226c4f78d07119a38e46ae861103ad0b561c882ef0962172c2de85b10b8e1f2403182d5104227f44fd890711ce330c48c868f1c721ddc1bf83810eea1d8c0bf887911961b7419c8aeb15da17f483c46dd85de0e44347817f112e23f44498c430616083c05d828701120214866886f0bfa177c5c190f316d90b56177839100c60b5419c8a59141e2bac57686dd15d10b56177839100c61f94346802b12f227bc4f4890718b6304c0bc8a5905aa2bb2609cfed16ad018e0548a9d156a018c558497992f226aa015c02d0056000c38390e7141d25e671c85fd0eee32fc3ba83c710f2304c468803d0076296453a81d720ae04d4461897893571cfc5b647c987220bbc57c8b8f17422dec0bc80df0a9e240c48588811902162c245856a89632624258882113fa1dcc63589071886083437a87eb10b22d7a258c98918d60f141e3839105de3f3c820850b096227bc4f4890718ce24bc62d8c4306163ea440e8db1041e1e2460488f7050e0e140bd80bb1832411c43586011eea26aa285c7c7155912c61c887630eea38e43bb90411f9e0f141778cbf1f5e224c44b878911fa20744fe89fb13fe241c48c8c4306160694107907f10de15742588957083e1f2428550418f8e287a7e7c7c714d1304e71c87770ec632fc3ba83c522ce3f7c3c481a51826207265fceed1206280e62d87c1103926263e38b6489230aac175445b85020e44026845b197e1cf45238a9115aa12444c48fcf14060ce457d85c90b6616fc5be8ba31722198c3308c9784fe27a47938c9684ff153c1c882ef1c72))) (q (q (ReplayFast.packedGroup 6 0x17c43fc8373071a0e3c1e182ef1a2225ec38387431132154432e85e911aa2ab4534823d16c523561e1850b909e205c549850a9133186c4278b5b14622bbc74881e910e30b9420547439a2231d406f90c88a4f3eac4278373078627644bd88170be2186c29385dd8aa21792293cb5b14621d0a0d8c3c3030201340d88a4915ae2fac5c88b67109e18ac2bd8db919160ecc2a186c907f607a41978281819603ea0d8c181009a06c4321828117262adc5148b57109e149c40a8c8b0a861afa293c84f16ae28a455b83c30a4d0a06321873705021f143a0872b16fe17745ec86591ca22e923e2c84f0c563fbc2f686bf0a8a150c64582b58e822d52140c7370786080456d8bcf050212c20d8c33b030201340d88ad9156a213c31584db102d06c61e18181009a06c415a8b93156e28a45ab884f0e860ec46458e910a861b243bec3fd1b0d1d0e4278527902e142e74882e508161aec3ed42b586760f0c0c0804d06da0ad426d8b6910b6142c57e81e9069a103415583c10c5a03d436486c31fba454c0a6853d02261a2a285c737179e2b6c140c1230501136e427862b1fde17b4784857b13fa066c40e87810fa61f44155854300f50ad61e182b5040212c65b48afd10b644aa15acfab02460cec39b82ef13b2344418580d3227a2b6c5e7828180a608ec7cb427f85ca1f5a11dc5450569080e2ab858f0b163d5c28389c283630e2c101823b09c206c211ec4af1f5d08ee5258201144d080e54a8a710403213c67541b19f560f0c1c581b104fe27f440e897f06e60e341c7833b05de276468882030402270c7d788ab1fee157c2ae80e5224a21aa100c33b0f1e140c2f585e70aae17c43e28201090e29ec6dc823a8407276468883c3071606c413f833b05de080c11e8db91f0109fe5c98aeb16ae213c895423b96d22e9441d8afc836306c47d542018a163ef45fb8ff2836327f440e897f06e20dcc1c6838f078a0f1c3df82ef13b2275c4f08d111102341c0d8820104fe270c7d7887b138a3fdc3ee855f0aba21ac107889904761e5c25784e90bcd09fe4fe881d12fe0dcc1e3878f0a0617ac2f3855f0aba17c413f80d30af63a8213fc38f06760bbc346830d041e21ac25842018aae162c2f585e50a0e136c7d741b1903a0e3c1e283c70d1a080414081b1138622544c388b711a2075c13f881d071a0cec1e387bf05de149a2eecbb5179e443c5bf452793b23444186821513c2341c098810b018a25f43a5877c83630a0413f87bf0361142e8248bce83631e3c3c989d906760f1c177868d0a1606c44be450b8d1a142a0d8c9d91a220bbc1868215041e0e34293800f11ae06c2285c9d91a220bbc186821513c2341c1c6838f0a4e031409881d70a16233a293c9d91a220bbc186821513c2341c1c6838f0962142e4c3877c896322cc467810b03ae04c2100c38d071e0cec1e283c705de1a3410089c3112a23440eb84b101a608f414044b193c2341c4eb888113b234441868131041e3d5a100c9d7110220743df878f0a0e164c2c581050ab20804140d0d1172508064ec8d1106760804186827f81a608f62bd82038c56185c5da4201841e085443781b1936e1df20c0c2ef009a0a041c8802b1542284c52e8b17030206c410084b104062c6411e85cb0b62171c410914b103e14245708b0b160e198c32c878501be023c13f88fd13de27a44838c67061e0a6c1bf44b187220bbc4ec89d719f6330c62d8e390eee20843078611183221c2101cc170e85080652e8a1315421a3458485bf0b7a2b8458c8c1704062764285882083632974550839105de08042588b19047a20848a5881f0a121e1458a88d513de27a44838c6706fe0e040d8808f11fa0a6c6358c42847b27ec6618e390bfa08f2258c20114ba2a841c882ef096217744f789e9120e319c62d837f0702452c40f850903621e14604836f11be23dc293829b1e6e0cf418790b515c2034c06c81e9203a057c32c8b0a8bbb190c52e8a1315420e441778e390eee1774307861110f2225c60c88cb11c621c44838cfb0fce0cf4570900b1616198c3308c09229627ec48c83812236057a438c91b13fa0e048a58509036230223f7c0df182e30bc18544b18402284c550839105de20844fe89fb120e239c66189191c721ddc1bf83810bfa183c3088b0d10f2225c46588e30182149c19e8ae120ae21c2100ca5d14262a841c882ef0d1a12c458c82010a1627ec8a5881f0a121e1458a88d513de27a44838c6706fe0e040d8808f11fa0a6c62183370fde2164582429b83ee0a6c14348d594ba284c55085dd05a908065848a5d14262a841c882ef104227f44fd890711ce330c48c8e390eee0dfc1c085f102fe1dd43b9898b10f2225c44985df02b622bc47189570402085c4378c43061e107c06991651cde049c2c98b0a89632c2452e8a1315420e44177868d040620848a5881f0a12190c3c28b15096227bc4f4890718ce0dfc1c081b1113e2384293833d15c24034585865905a9149e397830903ee0a6c10b44b194ba284c55085dd0ee62c342588b1084070e4417789fd13f6241c66189191c721ddc1bf83810eea1dcc0bf8879112e262c45788e30bbe255c100821706120c3c19e916483032c5c52e8a1315422c140c087c70b9616f42d885c715c22c245858b070406198468d89ef12ce3aac6cf42038a9e037c1e283c70722) (ReplayFast.packedGroup 6 0x1fbc0bc888513ea38e478d85fd1dad262610183c3030201344c48d0918d32d9c42d8c689a130f0c0c0804d1a1226e63a08b5510b626e2684c33b03620f141e38d091a3617f48944d1b943e29a455690a49a130cec0d88cc5998a01340c0885b0bda151471c85f10d9207a45088053192d2626101856303620e441e1818105de013409183390fde037c0bc8a4915ae2d9c485888500a6216c68389f51c7217c42fe8bb3192e2df46ae8c2f039e102c36486c305be14f42a1866b003e4212101c1b1030201344c4820308d525e657d88df8e6e2bca235cc7d0b7628c2101c20316ce2d5c2df8ccd15cd080e1e1885b0406452463485bf0b760a7e3a08ae884071b7c1e382ef0d1a0ce414f8b91156a29c45138fab218e12b44ec89d711be330c68889191102316c2d78e3919c2310c40e8b8308d6083c101429f8672216c34685bb0b4e33345be8ba30096333c4848cdd12f2084c3b8829f17be1cb41308bd7046e304e3cc871292f322144fa8e3909d2240c62d8ad51522291c36f83c30f7e0bbc3968bd70dea304c06d898b12f2155c4984ccf86724572666c3391f56276465fcd1122b926260d88989224e2d9c5ab873716be0ad422790dd0be238e44f786fb120e08346214c9790b617b42a284a9089a1f443ed878105ca01ec0f386c90d8e17c432188871c7126260c0804d10b60f0c4c489ab0a4e1cdc63449ab809a06040d88c7d135628c68038b7d0e722f324d5c9ab146217c44f78e3898fb3d6c5c84a318672241c67d89ed0fce2f324d5c54510b61afc32189ab1206316c40e87810fa126ae19c8a3093130604026885b078626248a489ab13721d04634d12b15f528c6177839121fe0c2a4dcd12b15d126ae2a2885b0bda08ec019805303d21f6c36482e50c5a18a403d49898672262444289e313561f9c5c849ab809a060442d85ed0246014c0d88989110a27d471c85f11356278c19c8c69146125e6274889712f226e440e874b0efd31a644289f51c7217c442d83c30dea43fc617c88513c63eac609872d17ad304e025890b1a0e0ce46ae8133039e040c2058e9d05ca08b253bc53d1a8929be02583391aba04cc0c281d7018a40844664a318fce2df24d5c85b0bda151425386c90fb61f4437a851d03c20b7c172801d0459262619c915d0361254632c858b0082118422e845f159221fa46fcb9111af1d045b641b183020134031885503623e52258c5bd0e0506c617781b1071612c462285cb0b62171c46b8ae716b22d5406f81790a9e242c640856b085a10dc73948d790aa31b2285c3f91b0d12c642a84b1188906c617781b1188a172c2d885c70a1628845578ae716b22d5419c80df0a9e235c5af821518f9235e42a88170d663a44458c7db0caf0aa437a450b8b8e16c42e58855078638cc28588b1147228445168a25042a195a458c85511ae205a0d8c855036212c62de902283632154675898880c70604177804d036212c41c58063152a2b645258b6917d60cec7d589d913ae344444083090616083c06988df17261fbc06c8afd0b9216cc0f4834d14f62dfc5d281490a9e040c82b85910cc2117443f406387160bbc0318a4915ae2d9c645862f0a8622c45c8895113562f324dbc179120626dc2a78739174616bc5be49b7926236243e849ab8ff61fe45d98bdf0aa21b34498890302f22bec4c3c5c90e722df24a8cb91109e1fec5d9855112a22bec2e485b31d0e315434589658a3e1f424a8c17901be40d2458c2ef0b4e16fc7cf87fb17462bec5d98557067222645e682150d9a336c732489988a21bca031c84f07160f1c177833b1f56431c39b89d913ae3444440870706120c2c10788991e66037c06c806316be2a0451c8ac5158e2bcc1d88c8b0b9216cc0f48e9109aa150c5ba8b9b0d8a369c32188b091330e2c19d82ef1f5627646888309041e1c1c4eb8c5b11021cdc0318b8915022b142d385bf0ff62e6c5798bab1132080c40e48f78cba2072270c62b0c5e186c3528a2919162d5a258c3c305de13845f584b106763eac4ec8d1111be2e4c06f8737061a3ed45e748df8b763e5a270c3c305de237c5b3820109c22e4246fc8df218e1cdc799833b05de3eac4ec8d110e0e275c62d83c31b7217c435b861b20d623dc5ad8aad14d215447d687f912fa40fc5b148f78c361a94427840b05ca3a442858a3891af1adc46b48df909e237c6758b5691bf213c1e18db90c561adc30d86a51452235e20588d585ca3a4244ccb891756169c11ec659173506c61e1818105de01340d8823d14922b5c5f58b67109e13841c58c8b0c5e150c35f86c90c860ff40f487d715f61e04667817889c3213c8958afb01be0ce43fd87f917662f7c2a884e1179a085484044e195ae142a11ec3c305de0db419d823d07161fbc2708adb16d22bf442d805783d20d3420682ab0782067c0cd86c902a6151402b44e185de0cec1c587ef0e6e018c42785ed16be28e457983b109c207a474887438a861b22270cc8b006600d450881e9069a054a031c2ef06760e2c031423d86760f0c177823d0e6e1fbc258884f09c2149e5af912b15e51386177833b00c73e2c6888062847b0cec39b823d179e3eac4ec8d11078612c406f8f46847b1cdc42785ed06e60e341c78527047a28dc5408ac51fe61fec5d588170aa219742f88faf095e17a4270897e847b0cec7c5884f102e)) (q (ReplayFast.packedGroup 6 0x263468d8a93147231e439c8a2480e73d3c5248337152628e400c8017002a3d5c01380730ee633d44e74f57866e27d45104f538b8e12927a7c337152628e401980370e3a28f47a38a15049a09d27a3ca930e6e28e2520c019002e00541e183d914a22084436881f0c9227544968117100a0cc4520824d0f1a2672799c3d91d453c9e2a78590985f17246174f1b8daa1b5c43741ab835206ac4104f0981be379a778c34d1d57045c6974d0f822e16cc6874ea1859e095a74fc257066939ce1a2831e83fb07f40fa830889fb1a7c27e8530982b10bc60a4e338bfa20426f3c5510bfa15a26dcc6071c7136262d6857c9acb238410b4213842643626aec66108be162a4b5c0df12d6367a6a2c7fb1259346e3fe89ce9a13172c6844c7986ce006400b80150b9a25e43f9c8570fe51f8e3c7889a8ddf1f9c6f385908073257c3f18c81110a15ac377830c806b00e401a8c78991f21446474d0986ce30be01a8033185d248e3b1802691a7154468446518ca2234a1cdc87912460e6a684c0df0959339649889d6999f00d401b83af064128663428a18999b0f1c7784cc58aa215a264bc18b030e374a0d2c661034931f612483d5066531e6310857e987f1e6469446e398ea1b8c4be4a6f861a1bc42b74a318a62074c34f49f5806600dc1738278939b216468a49b98d9e1b44434407380e600cc01b827504f20b0c17649b78ef61b3c3688c1493571dcc4e749878a9e35924c2c4a51d3e12a24c0c2bf183525e63b9802692a710e42198c1492a324c44f44947839e1a6246bc5a70af5235607b831c919f0ed41db807a919b15447e448a78a9e037c4b5856a90ff151425347c5884a1212347c1bf03d5184e561801d00362732293c6d105e225f226dc3490659135e2d5859c895b0e442fe830b18f215a2235c3591289108e4208f98877709341a98274853f0354179830a8477215c636420f8af615f40cf8ce483633c9461f40c190b60ce41778545018206c406f820f042a0c34481890b110a316c64089e31042190c35f85f11f5615a45f585510c362eca107c85b0bda2f345e78a39041e3eaa0d8c1b118f9083e4eb8c5b1042207c32187810d7e23543eb42038896338a0d8c54510b60ce41778203041e06c442d8ceb179d083e1c58e65042a2f345e784db0c861f12101c903110a316c4f188211f56190c5f5862b0d7d06c610a830d01a644f482240c18a8a216c2f6823b095210b401c844d01822fac5c980df1f5627644eb8c7518b615bc41085f10c861afa060c85b1916205c46a87da80af06c44068181009a0db410183bb10b6015c060820f179a0a7c4c38978853f083c5e6839105de11ac4db8a30841f1a3439b8fab218e28dc5408ac5095a254c23540c186da20341dd885b07860a7c5248ad701822bec2e485b30b7e07a41a68a7b1722103415582df0782067c0cd81490206044c087820f13d238e42fe8bb3083214f43338c548833007400f8044841f2e445d1854f16fa216c440858f0b22190c22c846118aa2f5c3e7871081832b545238391078e0bbc3468339041e037c0bc8903121622146338c811a0e27d471c85fd0c1e184420c8b7d0096357409981d7119a233c4628c19018241f2107c33915aa2a445238391078a0f1c177868d172216ec2d38b7d1746012c29389ef13d2241c4a388e718ce316c6218fa90616338410780d301aa25445d986170afe10b430984931952270c7d7904710d6135c2ac86d90845184e22e845f10fd149e025833915aa2a445238391078a0f1c3df82ef1c7213a466789031216319c4408c5b1a0e149c6ae813501b60354309855712a21964498858b0dae229c40e461389d2184c4c58985053a231406083848a4f06140eb88cd119e226c4c0866108be3ba4309429f87220f141e382ef1f5627646618d111c721a3c666829f14de17f42e48741156229b4851429f8a4e0a7c2df88d6853f0a7c293c5c90b762baa02bc527030201341b681b1101a080c1dd885b0bda0f0c4d5805712f126ae293836d0362203410183bb1a1226aa293c181009a0db40d8880d04060eec42d85ed0786149c4dc805715f526e62938181009a0db40d8880d04060eec42d83c3192e29ec3a089b915d1325e19d836d101a33141dd4c2f83d2054a4dcc34d03d210340a982ab03360f02293c181009a0db40d8880d04060eec42d85ed07220f141e382ef0d1a048c19c805313721fbc06f817914922a4456a8903121622144408d0713ea38e429385f10bfa18445be8bb31aba073c0eb86c3119a190c332889b1746117c84f49b98362080c19c8c2f137227bc483915c98d3197469e495198b6155c32c8fd512a126e64dc8b90985f33340d849b9901a0db471c85f10af6066c1e08989855a1bd2293c181192e0132101c1b107220604177804d0406149c4dc83390fde26245b38bcd1462216c4dbc545136d26e61e18c69078a0f1c1e18fab14de17244dc4a6f93b2330c71c85fd05de0e44688868f14b22a7485149898ac60e441e383c305de1a3409183390fde037c0bc8b671206242c442885b1902341c4fa8e390c1e10642ea8b7d0b0630bc537902c8833316c5b3885b15aa2a4436f84870a8a16bc5d187d10a9e1e042b58931103a106421d8661126a270a293c20303620f0c0c0804d13123424293873718d1149e5af885b0a4d34261c882ef0672) (q (ReplayFast.packedGroup 6 0x2aec6298adb0ac6024c048806f00da02546cc87e713b2330c7198abf132a2b4c42d8e569b332a7c19b833d067e2a9c5518aaf04520fbc52f8c269b2f2a7c19b833d067e2a9c4728aa298a7366405a80b1206a1b142f68091012a314c56b85b10fee36ea629c7f7206a205c1c580b501621b142f68091012a365c3fd868b0b66169c54f8ab718a61f9c4ec8c751a2240fc6eb4d979b2e2b1a6ebcdd7154d40fe06f8cbb1fa20c4281ac61b0d49408e18f80cb184d32ee19e87ef01be32ea620c551188140860e88698a03b03a40a44ffd9b962b7a7fbc9d913ae25ec62d85e30e9a20727f9d1370a613fbe4ad85309fcb024c04880950c0e17f45618669157d3f7e09686989fab16c42f64e37957619bc8a64e0f93a632b24fbc2f1224916264fb8ab30b121cd4563458993ee3f545658e0f02063f7c3f389d718b622042c48fef103a1e047f78583012a38dc379844909021c4271bce37156d16264fb8ab31faa2b2c70781031fbe1f9c4eb8c5b016a02cc6f08fd51596383c0818fdf0fce275c35288810c9e16245618617156e3fd47f24fdf816202bc7ef4e0f93ee2acc7ea8acb016602bc7078ffd1fe62adc2a78fd513b2392c63a8ff69ffb27dc5598fd515961e047fe4ff79fde204e2f890c110253fce4fb8ab3016a02cc7f986a50c2e1cec5618ad30c9e3fdc6d78e4a9fe73f545658fef1fe6164c22c8ff720333e4c72550078f021c5a7fec7411a562a8a7fbc9f715663f5456580b3015e383e3f38741066e383a7f9c9f7156602d405988e713fa378639d8de115a537ae3fc8ada93ef3f544fb88131fde2b1c56580b5015e01c425384a908b2109422b8deb0fce275c62d88810b26040c41083c3066a093439b8aa29fdf02d405886430c9e1b045614deb816602c405780930122025419b8dd1153e05440a980cb01ee028c129906504ee0cec55149f79faa2b2c05a80b1015e37ac25384a9156e1164216854f1fca25c44b08c7513c215ac3f380d3066e37444fb4fe58a9e3f5456580b5016202bc2c585910c86193c0818ac30d8217c42b38c7513b21f9c7efc33702a2374454f4fd58b061bf405a80af012a1ca43e28ab29f7b03dc2bd47c5894e1f142544ccb879a0d0c03a8fad031e06541c48405100e0b04665831a9f5b0d0c18e4fa986a61fb27cfc3311d420cba7cdc19d1aee3e5601180fc9f230c6c1d2c3a5074e01ea7c6c8110eea0e546d34f8b92ee28027adc55d20313d1e3d0866d0a4105ee4bd85e30bba208428181af017605ec15f8895113e3024465886f2122057417a897c9e3315142dd86be9d27092c389492587220e5c1e489251b4d14967af86950d3214940c18c1a9d232144744c2e70fb539ee2a2885b0d9114b603589bb0efd104e2968605145106c62098e7a802b00540d848cf802a233a6bcc0151af1106600a8418841f00541074d27802a419a684c01520a1333e00a8d268133005404c4097802a025a022c0150089283600a8a0c8137005404d4047802a011a645c0151e31012600a804893f300544fc4c79802a3a4a617c0151d21309e00a8e8897f700546454625802a189203dc01500f52a4e32c881c94a313b42664a4985560bb2520c6d312ad28e61538292946b0054023804506860cc2516c19903d928a63278694944315142514a1d927a302423481070b2127d62a7856b042a27d4219830d06220bcc64b886f0546224a50ccbfb062128561a583cd1d4527d610882f1061927261ec89ab86960cca305c11f065d12c642c84b08067182c62140198382048200bc6591b61005600c8017002a00cc4e8834f13922a4c51c834b0e6e26624d4c84b20e9267e23086858aae19142c5445b820e196c82b40c18cbe2082031c11f066900de1cc80db062100d63308d3c8067288400c8017002a00cc52883d9196628544e44033944200dc0198a931472006400b801512f2006400b801513322a4c51c80331356288400c8017002a00d463c8f47139100d601989ab14422a4c51c8019002e00544cf8035131a34bc08180630e6e2722032c1e10819018e00c8017002a1a143f989a90b82171c2da8a29146a28b4303908f184e367a01ac033135628840328019002e005401a8a490d0a1fcc4d485c10b8e16d41778391145228d4516860712d500d60198a93147201943f389d91a2227b450c4033935628840328a93147200cc00c8017002a273c66789a90fee294467a89c90fce27644eb8d1118b6220401a899f0ffa287417780371332116c026821500c6030418685bb01be28a201bca93147200cc00c8017002a00dc13a89f5049a34224e9c3c3104124b6161840c806b26ac51087f7185e28d400b8015003228846678a5114820cbc0818117145a2894847892d006a274a512c5571eb526ae5108a251492317400a8017003226ac5104f81837610324d5c02713561fb2512ca2515261cd451c4f758f1a207a602c10318093d6e32c858e9eaf14f43e84f4f839e3b626a0c1031a8128f632c8820942b2a4c51c871d0e6e28f47518a149a37155c322858e93572a4c51c8019002e005442689aa9a13267438d802694830f3450e8a35002e005400c89a914823e6a032cf4f149201945288337002e006400a8cb313a128464208cd080e7181c6ef40659032005c00a8019066e3d3c5248685135201cc4cc833913a228446848a3500ca) (ReplayFast.packedGroup 6 0x220471e858b1b56116438887ed0f0221047fe4dab90fa2b1c0368ab31bc22abc1ad8e091576276c56d8dbd12c6220472f8ab71c7a415c08186f5044636ac0498257188d38f60368ab31bc22abc1ad8e0901f62aea6f5c34307b20cb26f0cad710fa2b1c0368ab30de637ac5578c8d198631d46f2842d014a2b0c05a80b31bc20d0c56987db10a22b6c30388111b4615ba4f5c87d158e01b44f54dbd80da2acc43e8ac70de636f46f5c44f156d36f643e8ac7014a2b0c61ec607159f3fd46ef46798042088c61340fb814a36f4561406d80da2aba038c0d300df0d2418e406d8cf202d4059806d10ae1f6a036c67915a601b4567876315b62134668873f154501b683f8095012601b456f8acb15a61e1c0528ac30a5e024440287f9157e2b6c324881d140238b483c406d9bca01c42438fe708a621f45638679012601bc04a86f500da008440380fb052620143c084cd0ebd03ee61e8dea80db21f45638e3d00da028c11190510b5639bc3f8836701f530f60528ac315a614bc83f8de500e2121c7f3845315be19e471e8093012202544028abf0d0e17dc61e8abb1b9632945144fe7814a2b0c43e8ac71bca112455b907f15be19e42168093012202548468857109a2b4c56d852f0c0e1d8c5678805157e15447f39078a11b009443e8ac70cf201bc3f686f506b63344116508190fa1bd4563507f9c6a19e283ed07b1f5d41e632485f70d29419e05a80b310a21f6a831cc751bbd19e633c8ad6a0a30254012820509021c526f2c87d1bc941261f1832ca08f193c2c98c6110d9411608b83470661410601080faa07f309c81180211f3d40d63298cf69fcb359c6e54fd5816602bc6c24dab90fa2b1c05980af1b5534f63298d3c9b5708a46d54e5b84520d5c18d4c3d9cde032c61e4e578b8a39361b487f09c93170c2bd4e3b81ee15fa715c245065937ce01080fe90fb21f456f87f715b621f46f98ade9c3b00841028c269be71da470e4dc187b235f26d1c0d307160c726d0c79f0e25314e05980b10696368243ecc5315ae2abc05980af0e6e1c7443e4c539be62abc6d189db18a5368e6f98aaf1c5637cc5578da31b8202d405987990fb137ce6f98ab30e3e2b2a71bc02301f537ce6f98ab7155e170471b8e3b15a61dcc56d8e45909a1c0a71dc857194e393271bcdf3156e170455787eb1c5721346294df39be62b2c6298c6f155d37ce5578df318de2b6a6f9cdf3155e029456187730c0e2b4c42b834f016602c4206840f07860e2c706cde9103d37ce55780b501661e043c38ad310ae1f5a643c7f910c1314e56d87731c891a96102822e8bdb09e413b8205046502962f68e0d014a2adc6438ab30b761a9486e8ac718a6396a6ecc809157d36962ab86591b35366630186011831365e0259120990f17b4557885915ae216c71d4aa7804205ba2f6c0a5156e17b42de85bb15ae2acc33c8aae8d4b029455b86170d4928764108a038366163a33cc0b3015e1ca43a0887c8b130f0c40f40a5814a16242e48ab30b962b5c71d8aaf016a02cc6434589955e19e456f80a5015e17b442c8ad70b1220ec55d49959406258a4a6c6111021204e30784350acd1a8605880af00da054c0a880cb01fd19e66f98c530d4102960528adf143a19e44098ad7129a1f9a409c0a51c862b7a33cca1d014a2b7c33c8643016a02c4409478b8dc610ea33cc9d7110227640528adf143a19e42a780b50162163c081878b10273924362478b98ea029456f8a9f0cf2314c56d8fe51b3e2a9c6328aae814b28746d280a5154e204c55740a5953e19e42a78c5315b6265456b8d9913ae22047148cfd18b6276463a8a1d14aa02d405880a51416367c3bb85f10c22183c60c86c51812190c3c5881c90272a7c33c854f132a2b5c6cc89d713b231d450e80b50162376432186c51026365a6eccc5b016602c441083c306861032409c6fd102526566298adb0cf2287405a80b11c7a26543624dc1812a024c0489065103202cc0588dd9069e0604715840c932b160c40c8095012226543454a1d98a62b6c71b8ad710aa2b4c0488093012a28742fe8dc1157d38de557885b1c6337845694e29820e198c2c74e1586963a8a6f0c0b3015e1c8c39e887c99fb220462d8cfc9baf088c1904a1d943a38326e8c795103d36663f38dd11b2f1c8c5654a1d8122024c04a8a1d157e314c6e04a1d9c62176c3528c5315b619e454f85830ac602d405980b1015e024404a88190d161b04557885910b62b5c2ea8ad3090e1dcc5638a1d0fce04ac60b83371c2a2a8a50ec6590a9e29540528a0b13b2275c63a8cc312f6316c4408de70ace38cc2f1881d01ba06c426c82a30f121e2c3c38c19143919e655d867915ae38a47ea4d6793fa34de4b390c0930334dc6f3467993022b1c55786790e6a2aca33ccc5315b6359c55d80b10b5e39ec33c4981953e36646cb8981155e216c5698dd718a62b6c0488093012a265455f4dd798a62b6c2a885fd0fce36ee4ec8c75218126066b38abb18a62b6c52a80b5016202940498091141602542f686c51c6e16bc321866515be2acc55f85fd0aa21f9c64c89d913ae037463a8cc312f6316c2b38e330bba178c40e8821086a0a8c0d78503130136666b38abb18a62b6c05a80b30162024c0488095071636642f686c51c6e16bc321866515be2acc55f8e3313d2316c6f04d998716))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc2155199875a07b28cbc73d162546563b98bd885db09dc13a82a905d9314e1a28c52a32701ec2288578a31f01dc0ca918ea3230efc03b8197033e463e2a486c0a31b309c07e8075045d462e3b48b78a3132bf43b48af6a30f1c4c12a80faa30b0aa41755183a2722e928c0c50f090145fe1748e98a2fb16fc85e857aa27344e45cf517b8f5e1ec420c517994f605428bbc22b0df13cb679685a4a2eb347c34d51738a9e37e28b8c2c305d51f8e3c887e2a2df0d34697516b81e60c722f4c5fd0bd1459e1d683ab00f545962a885f31931455e42b8ca6a29b17048a4c3530fe11a3e364868f0d7d451e2e08e58a28709346e051398ec62e8289bc3e5226b0954196512b83be0f9c08981cc84fb09f47d74fbb99860a126ccc7131f761c5247bc2230df11e264ec8cc307220bbc89c8e388cbf1da45cd450993b2275c6618c5b2296142432f878911ed197e1e3877722d6226c7c6450993ae316c8a589d919861ddc41085090cbe226c6048d991f1944a602984a0a24b0f7c00e512187420e7c03d511f895e306a88ec7731749446e1e6832ca22f445c588872b178d445e38e87371625443e5e7873716353e465e085f3176501b60368f90919f01b44674d7980da35e2107c06d041d349e0368d26999f01b4667401d80da007200dc06d0035007e036801e9e5b01b47964c7980da31e274ac06d1d2930be0368c2e9aeb01b46ba4bfb80da2fea312c06d0c4930de0368c3680a701b4029405580da0152619c06d186501ee036807aa1ff0a8c1cd4ce58a9e33943f350f58f4243ce23a87169bff0d446ff50ef80da188c30f807a802b0d1c07b801498231fdc60850e7855a08ca872c3511fb94186036801f20c143664748a3c874b01b41d2401580da235418f801521a30ab40cf83bea19b01b4251849f0b9a014a864c06d003e447256dc06d06621c5456d8712a18f1d8c5e950bf80f208ca85ec06d0c5218b403d498d80da007400d801f131942ce1518c18a14b193c4b750a386ca1fca266c51508521332850c11d0669423610e8f1ca103008c0904d25838234927a3c47f0a7a3d1a83fc19503d5419e38e8b2ea0a311cc2ce4e199c322cca80ec78d1661386670c8b2ca02b0b9c75b4ffd90b63b0a7f9c1e90d8d3f9e3b18b309fab0b942074f7980da09fc6174f6f80da1f4c3e882e50a8630bc5fd88169eb3046c04b44398c0e193c6fb854f13fa27ec500896711ce330c7168ddf1ba6162c4088a290872061c232877b1fe509b6036826d00a53d261b48f068a1b14348504ee7809a2c7a737c2d30659397e0e481cb065d390e15282e89afb09246be4e3f9cc61a6271ec24704e938d612a87129c6325f44fd88269c331dcc59b4e138a3602926c8cc5b125e208440e85e3057e140c6c84de58ed22cc26f0cb651bb31dcc5af464180ea19026decb4d1b571dcc5a34d25819e05ba20cc06d00361062684cee7170e17f45d44c7d8a1a13ac2a54c5384920cb20f8c1ef03e20654028814e95bf129425384ef08ad2b6e0e38c3295af10b42524ad397361dcc5d04acb80a209e2563c05104ed2b0e16880a28fdf047c2cf40a380da028a094c129179d1ed63ee8f5880af0be402b402b84b200aa256c55109591ece19e87ee830320640c0406185f2018231dc7b301421ed231bc63700ee18ea55dc55122692ade7a18f78924b0e64492405784b2015a015c819005512b617784ac83030be40c0406190320182469c2ef11a52ace0548e3e955f28ec80a4aab8f463a4a551c7a90e312a7e1a58c7c94af169c89e4901853a240252ac2c91edd28e61038a3894172f4c3b18bd493f310b424f49eb894a143c25449db8ee62f524cec06d003a006c00f899c93a3295c599487d8ee62d92350c06d003a006c00f89d082533d245f040fb980602ca00cc0cf003102ce036801b003e00744fc40af963209345eb40a580da3492051c01d1a1102565c98bef211e2e92049c22d0df10246461896c80db01b455780af15ae2a8c04a80930122028c832823b18da38d4569884d15be00ac70c8ada80db21f4563806d156602bc56b8e5f156e2abc0528ac306ca382455d854f01662b7c11d8c6d1faa2b4c4268acb15b61e1c05ac6071fc902ce0578e4315ad02be05789eb156d02c662d8dca815f2abc0588aa3015e2b6c8338e30815f02945618607015e276466180950126024405190651c722aac6f88c52815f029456186070ac621f40368ab3012a024c04880a320ca295405a80b3015e282c3f38337067a09dc54f824d0d422b2c2db872315762b4c2a787db0faa21143c08adf1b96193c4fe8dfb12ce0bf42b440b181622b6c0528ac313d62adc3038095012602440519065067621f456386f50de608342168033155603ec4ec8c750ace15446ec40fb812a024c04880a31f564192058c7fd155609643fb80a30fca029409440a390fa2b1c05182232101028e058806d156621f456380a308863792058c0fb15ae36ac4ed8aa3067e2a7c19b80b1015e043c80e49db9b560cdc43e8ac7016602bc70940fb9b560cdc0368ab31c122aec55789db15b636f44b1888101f621f4563806d1566397c55b8dab066e382455d854f014a2b0c3f68aaf13b6210456d905715be181c0818d671c1d36ae43e8ac700da2acc0528ac3155e378472f89db06b62adc56d8e09157636f42a7896318b6) (ReplayFast.packedGroup 6 0x4d060908334a67f0b9c1a58404a4f749ec40e533d8a9e366a99dc769243d37966f28b2ca673153c7e05337a58e2072964c7a7108a4b2296bc045008e4b5a99ac76116bd4cce5bc8bdd214a2ef2998c85b18a94c6e98d8b8ea65f0e7491d532d8642051c18d532b8c0e2e32994d08f17394c9e3b08b46951f02845475325900a04a2991c54f22714c861a78e52a54f4a9c5df531fa5ca2e2a98ed2e917494c6e5f38607177d4b969728bd8a63320149475317900a49c298ac34b080d4c4e40892aba5562cea988c1130831417e82f881ca61f3f7481f413b865a04ec19a530d8b7e3ef2985c6431c954c265a6818116654c1e5a581811661033e0678044a5174a6494592a2a60b2d445a28607167d4c0e0e49302a447488c5f65303838217ba841d08317294c065a2864f1681417e82f8b64a5ff0d1418d52fd85560f0297dc70b10394be65ab8b6916ba01cc5ac52f786fe4bd60d7815ea5e72e1c5cc8b2b18962bc2143c38507020adc14352f196824ba471c52ef8e0e285a506c34b141922760c8889ca5db2e2c5c18d9b16d94bae7a18ac0a5d32e643038b82a5cf032c02252e58c0e2eea971cba517262cdc6258afca5c32d3471c8b32a5bf05b404b52dd844a0c6a603cc0717714b6e0f08e7aa5b30e441c252d7866e0cca645c5a10196322a96acb6b25a72d646e58b5ca5a32e945ec8d9b16fd4b3e197832d008a093c20c52cd88320cba965c7a305be4972964c2df0fad4b1e96387870f0a2f4a963cbd50f1a2f72962cdf516a94b0e1ad831ca5832d3c71c8b34a57f2c7459c817915fd4af630e807aa5774adc8f852b99726153c5d252b79c723f9a95ac0a50e3148465bf8bd90e4a2f9a1f9d16724210fc61f883f30d8d4ace59f8b9503022c92958c347063d4abe3b189c0a55b36f45a841c3838e070c0688096a5570e445904e7185a639c2954d1671f594a9e66a8bc2a54b20443038ec0a50b4a145f752a3a50e2fba94bd29716a1425684a8b38a54313b42138452a53f34942f7529d969e4a6e5f6818116694a665a88bef252f060459b529596820604593529381da0342948c2d7141d4a3e5b1876316c94a365aa8b610e4a2d92928d25125124a2e7f3818123e14a260268b52a50f2f8c942c76317d11c263848a1aa5072d8c7ba8b60a03b407459752818686279293fc419023a11e4024527d8d9a2d2a93dcb630f1a2d8293ccb69247348e45af51aba3562f4a93bc425090149d65f0878d17b10abe11882aea4e7006c013497992f2273a0b7c0cd02dd49c69138beaa4df200454b526d809a2cea935c07700f20efa934d22917a9499e410881f245a1e1c917526597de498e92f8bd0a4c32fbc92fc77317d1497642d87d6a4b7072c0e185eea4b30f9c1f2801ca4af2d4492acb470ed22d2a929c04d1b7905be0c7816ea49f493c5995251809a2d4269cc2ef1a71493e5978725164549363b18b629dc32e347708b8ea4972f7c3b18bea81ff053c0a8819501fd49265c7854f1741491e3b18bbca48b459c921c343063549065a0854f167d48fe40287fb0251487e90f8b88a47b27f4410523b86b2235291cc76916c548de5ef8bcd0ed22faa87bd0f717bd48d65e4878d178d2a5e54b8beea4670d7c18d523197de2e943278bc2a44348845cd522f9776193c5ce522d97d22e843278bbe9d033a0457b522b97aa11845bd52298ec22f4a734ce6917921b4c5e35225a44a2e9a913cc5717c948965e280731729488e5d1864f178148863278bb8a43f181c5dc521d86360c841ae80fca4371d845c75219966e3f9e7f38b32825329cc0945217979a2f943b98beaa42b12744cdc4ef08a525e64bc899aa42701dc03c83c09fe7216c7f9521184520d5c19149c7803a271a3a1c85b0e85483e27784f30d91483616d920b87aa1032904c40708160d340f647598afe034c3ac52079bbe159c2a88b96a40b10fc25184eb0855480e03d916722d538f610d8e3ca40313cc8b34d3f8a8a34fa8ffc0510b92054a8fec2f7126147ee08d85a4a3f310b462451f7844a0c8a432c8350fee21926c4c0f71b113e160ab8f84a3eb0ef425151d98cfe19f4051465f8cbe2e7a419c83523b20cd48d6919e84a319fc33e8833105e094405951f3961e1cf45df51f196961d8c5a6425184aa0cd48e5859b04a147be1958718a3db23140ae51eb8b5241428f4c3e507ce007a8f0c35123c1479e5c98ecf9d9e2e228f2d1d723960f9441891a50e3109be16d826e9e5b007c23c8f2ca1e71ebc87951e3849a31628f0c3e723bf044c199511d974244745cd51dd81be2cec2568b68a3b711f402451d9823e45ea8e5d1d7066a42848bd91cb0089475e1f38062a3ab0d4453d814aa3a711fc74a83df07c202ca8e8c11f07ae0cd28dcc47f07ae0f548dc51cf8ec62fba8e6c77317dd472e23e8718a3930d2c65a51c7849a47161a591c395b638528e0c19503d946f68de8be8938f006c00f89c6a37b46f45f151bf823a16928dec76117a146ee1eb80a506860f5420c8330a37300748d251b78f5a1eac20c51b58a8646ce4678816a363238444951af8ec62c528d6c67f023e1c3c2d251ab8ed22f1a8d4c79f108a20d28d3c3451d45469623e847f003601228d1c19703d5275600f801b003a27528d0c5a508fe02ca77bc25501461ebc77b519f84aa349c2d2519d8f4a2b0a8cdc4bb0a42)) (q (ReplayFast.packedGroup 6 0x31b4420834f0fe2216411d87e518ee2e745c1931d16822e8455c8a7517322c9c9788ba705de0e443c389ef13d227cc0158967120e268c62d8e2d24ce333440e914b0862270c44d889f121e24fc0fa812320da0d045b7904b0a5e2acc34f41f594ea28ac5c185d115da121c06f8d9d061e1f7420e907103ea1c3263bcf9d18da210442c823b286641b463b8b2f164a2cac59c8b331646153c8524c779f3a4c946368859108208eca19906d288231dc5a2930527f22d3263bd333263e2eec5ea922f18ee2dda999d4370dbe2014999543985de153c71c8d6713de499c6e5803512ce255c5198a7d1582270c61286d50dae21aa0dac39105de290c546931b16f638e40da89eea6670bbc2a792c726661d8ca1c5441a86a2d4aa1bd437167d50ce7ce8c6d1082216411d9433164a2cac59c8ae3212e181c327941aa8673e74636884110b208eca198b49167e2d14982924116a62d34572864f1b3a1e1c43a54339f3a4c94636884110b208ec36f9437286a2014a19543f87ee09daa19d43d05de4b1ca199438a87b4c7c4418af4a867153c1779433110650ee3b1932a9107220c71c5439977e290c546931b245a37ec6e5543395e250cc57b543787222e2c5c38b95171e193c3c3881d13f6330c952c805254950d65e28b951672181c71c89ef12ce3fd49124f498b9a3d22a19c64f1f8150b673386f2a84b215467352d58b9650927ced2d5264a50b41a48ce71eee1fc40c885c70d6a3e72a18c4631a0550b659d880125aa50b45b08b6516422dac0c083530fe2171ca17c72516a93dde2e58f76a85b4b5442a942328573ea4a14cb61284f2d543968b04a84b0da43fa542390aa41d296ad2d516d106d64b381b51fa2377a96ad2d516c13e762f792a10de506d6230854f120e239c4ab830f267a164436a86d701b206d47ce52d5a64a20045ab8b5d0c0e20145ac8b6b0a9e359c96a540790c23ea2520c9ef13d2316c96a908314822f8a72ecb5716ba181ca0387dd0de610b472e542186c241ca72ece5d2625507e1b490729edb21642e58f6ca83b1164291849ea69f1dcc9a7540997de2e9491893aca64b5024992541b84be372aa0ccf7f13f5505e4029278832303f418e831f24d60642a0ac2ad00f5502611d8b6904765022a09c7811b9503f6066818f01f950462dc8e4ca81f20145a5540d8fc2502e615831ca80f2c84177940716d15026402923890cf2d544338ae6a80f4c4c4f789570a9e2d629edcb5527b62d7aa02c4f10fb5500e3968b10a80304747cf53ff809a2d229fed1610acd431e5ea8805218d4fee40292a2a7f3193c4c353f7a6122fa29fac77327e7060459653f197ce1e1c5f753ef97961e1c5e853bfa77e2bf29f6c25709b54fae30b85bd0af149ce00e927291130d2444453e9a5ce27929f3c43717014f9615482ab06414f8e4028a72914f0ce445353e18b9634ca9efc96112bd4f761028046920b118448253db96ae2d6430393daa2b3456458552cfa3764b3a96acb630f1a4b52444c889207d4f6e3278df6a7b3407459c53d796f21e345c05235a46a2f429eac2a9055a102a82ad05517454f4e5ab8b211c0a2b9a9e8c2291ce54cd699a8b6483230ab40c8807aa79f047c20c53cd8a3a1464215809a8f6f027c04e87b6a7972d249e4c72916794f1e0f286c0a78b1b5421d53c3a5e22c9a1cdcaa907354f060de81c702a14efe5c98ba51b3e2cda9dec7a707b620d29ddc7a708314ee619d89eca76b4ed45ba53b7a6562f829dacbc717124cf45cd53b383ce1b129d8c36308194ebe0888044956f2adc82b53ad8a9e3eda446c88d12714eae58f833d15c93ede7bf8fb6a75303d48a953a79b123ef4900923a84df090c13750bb8ee61da485d487d90fa2d7a8cacbd5232a2f1a43ec87d16d14e960ca8197063912ae25584f4a74702fc0724d7d87aa35f27dec5c31f7947f681491fd10d1414e0e59052a7430bbc49851298d5a07a4894539f8762205a309c01f0c254e7689083cf08154e6e01080fca7230f0c9c88b66a7330d2c7158a5f14194e5e5a082ef164d4e565a282ef16554e4e05680a90d3d4e465fd834b191d41f63bd907c9f4718447d14db58ade159c0708db4a71f089497f538d968a38e4595538b86c607a42075389832e1b129c3c19d00f506a60d4869aa70b06ac34d53839de22c7a9c0c04d168d432600d90c8a6ff150427a537d8e16162a9bdc89b0d3a28c64ac8530929b25645184131820604c249ec399129916163088c97102114163fd8bd8896f1ff45814467a09a106c23384b7129e24f220ec5050b0a1074233537990b64dde0f48d3e831b06e40c681eaa6eb15142d786be9417282c5ec5373a3760cba9b8cb490f1a2d2a9b7c6110c1e369a9b6c10f00894dae1c882ef06fd4da619d833f15c54d9e963881ea6cb1e943eb53638f4a20d2892c3e122494d866878ae6a4070d6490150618036418295ec61925794d7e2d98ff2a68f0f3c9a3535d8af215fc07b85d68c8301e4320535b84fe01ea1f8c53d07e14d661ad89e4a6af4a3c5b453559d0e4b32438c87100f54d4e5c3852f16d94d269a48bb8a6a3012402285a2a69f2c5c5f38bcb169a2ccc57c8215067200ca9a6ccd71bbd261e59e8b45167e261c5a4534ba4424d263b48bbca317462c5ba532ba6562ef29a3c2df08154d161a2831ca6872d7c5b1876116c9) (ReplayFast.packedGroup 6 0x1e743e9508b97462f5c3348bed0cd6199c830854f0c86422ca228be4a117153c7bf8971267a2df442d8d3585be34324c6c06916cd14160348bd72892422c034d44d00d214144c68b490da6503a4c6c669131a1fec69a90ab97b208ec8634d359a6a08ec42c8cd103013f1e0c08d6386ca1fd269ac6d3224526365b086d303a91416034898d16c2141442c8b8b173a153c5a482ef1262240c1c88f6d15ea037c69a830a931b513403486670cd6358c59d898d1fd22cf41a783d5065a09243968b029ac71fec177944d00d219a4333866b0c860be46b18fc721562e942a7895f12c24cf47f48b7ea1570be433586670cd2190c6b18fc7215621643218f6d257e0d943fa86ad0b8e015497889d505b610340528276a5e30bbc2a78df908c248aca228b80a57f0e4417782f90302420c66d92bea15708ec6b14fc790b208ec7b8ccd12565358e5ab8b590a9e0bbc4af8961267a1a845aa81b528322daa0dac8550a8a358a034d44d00d21fec0da8b9d17162eec5a487dd0c860be49728bd910024ffca1e8e8f1c72516c4f78b7712ce239c03984890b1529061b387ec836b1f7c32186cb100229043fd81b514ca2d0450d8b3f168a2d4c9828dfb103a1e1c443c23b169906d64008a4127b6190c0da8ba717422e943c3888725e106d63ee880114821b2c36993db05f20134a0486d70daa1f7c3218f710246516c9da8fc7286a06d47e5cfcb177d3f1e3ee8bef1f8e2f9a0dac2f9286a181ca1c878703693dc685582f9278651745258a9517de2f9c9f88afd12de20744fe8dfb12ce239c30292e3211e10ec0828f70a8bb0be4a1a8607110650e43c38af8a813190c5c38b95171e1e1c40e89fb198651829edc2f91dcb3b9402653b5979e487c9da83911dc62042772c85706ca0b9c788868903963b929e1cbcf243e220c5794a418da6503c40086d30fbe1fec5ab880514822f846dc8bbc930f2f3c5e893db177101a60348b9d17162d245dd945d0a0901a6a26864305f201a411d8801130e2e9c5d08787103a27ec66193c30ff62e924c3c8010476190ca31940928be0d9c3fd8b4d260a41cc4c3545f96a62b943fd8b450a9e4c14a2f5409a8c6200411d86430ff6153ca04945d177e51145e25409a7e25022a31c8010476190c59f8b8f170e2e543c3881d13f6330c3fd946197260e44952545f9b3a258c62d8881069e21b46a090568fe70d9c2e687f2a8bb153c4a8545790ae515aa2dc5cd00a23cac34481c9037e3b12a0cd41920bd26d600d801f003a26d272ec7ff15ed01a672e8068a8b320f47d454579f520132a2ac5cd1cb1397659d8805101a0be472e9238a8a715642318df8a89b063c5eb94490ff6063ca268beaa8a30b841138acaa89b2014a26544f81be312c7e8830ea89b063c5c88b4f05de2e8c2a7895713fa24c44f48bd715222b545238bdf10022fb449e8f75006a1dc43b78faea897113403d4f0d8b92151478654498da6432a845cb9121162d3aa23c0e10c1215a2a22c7871f6d510e0708568a1172f045d1854f12a2422a0bdc55102f522463c888909f1b1ddc7c652679032499aa00c02128013d0e34680608bd315442f44ccb874e332a27fcf4309fd05ee016817a93eb33a44fa45259e8614923dac0410f6951061a1944080af206402b50af88ca42ba894c6b122514b3e1a192ce8737286c1cd518f833a463a7bcc85b1ef100ae17c802aa3ab47540a64ddb8be6376a7b7c85b1edd4ea62df93a8a5b30bbc96c512b8cea44aa906c34b2419458e2d9916293ef0cec4fb4d2784aa349a9cfc851273d4ef642293bc9f370d0c65c4a518aee3e6a213c42714a12546177860712a238e2565c36315954c963278ec8a51702ec143521192a24c4a0c7c7fb031d41c676688cea08704f47cf4e818fb63c3c2a341f586164e84481418f83ea063c2d887f1069207d40c785b10fe21fac42a880106a62014945418f831e0d3c0c7834920e122265b4904316ad063e0fa93250fda48447408d4d0fe216e47048055288222247cf94010456011437992a1088e459c03d831d031e06742f7544184524bfc1ff8278a7f74feca13c72d0e4a2c5a9fdcb7b0e4e2c1a908cb61264a07d47048e810482509a740c1f50fda382483888571d024842923cbe70e4a2dfa8f8c3f706593a060fa93250fda41c442b88050fe216e49fd8e812187491c5df4e81a3e2181c7f392bb07220bbc4f78967120e3a0406f90c3061d4fee83887ed10ae0f2a838c5db16ae20044028b6920872d845ae8b6b0c0e4c4c4f789f113d227cc4b389b118b638b4669843124f62d8c32a86d30f1a2c8459d8c5b103e4e841e28aad14d2154c604894f20e23e761418dac83eb3e740fa9043266721646575043a64a07d47ce835b1a9a32cc82193fb17b22f0c5f7923127e220744fe88e7012a040c636933319bd4fee82193fb286f201489c53fba64a3e740fa904307964feca0d906d286602d45dd8bbf0e4a2dcaa19c805258d506e1ad83cb19662014963941b248e02d62a780b49be337c4a06541b977e4c6c916941b15f14fee7ce81f520860d6c65993faa7f3201494353339f3e42961f7904b84524bfa6dfc55b1b7d2ade3bb86070c9e334c83d8ab693f311644fc50439f3a317c0fa4c7789e61bca0facf9d18da210442c81f516a22f645c98ba5166e2fbc91882ef0a9e3f0482141f59f3a))) (q (q (ReplayFast.packedGroup 6 0xf47938a748c9b193484f54ef8e761cf458354ed92522f9453fd4b9179524a653f8929163153aea4c8be529372f2c39a8b7aa933526ca4c8b7c981b2e1c6068bb8a9371cbca4d54e984822c5aa73cbbb0e462efaa72c6f5044e01eaa71c22920e24bfa8facc7d23e953863668df8a55f006c00e92aea9bf00f472354dd969a1c8c5a454db8c0e153c4ec89d713c233ec63a88811c5a393c6e9909f20ae44cc34a869909f6069c0928ab2a9b3181c98954d796764e8459054d597761ca45b954d3a94e2ddca68c735178d126e24d87d4a99f0d2489b5479a742275a73ecb7b1cfa51e29a9d353171d533693b86f2a99752ac5bb873b17a953265dd8b8716e64cf45cc54c785ca1f4aa62c1351539050e2058143080d530e516840aa9830aa43ea54bf8a761f42879c24d21e50b6638e8c1715e5090e79b87e684330b64121821904e152f61a88051286952ee02887c4a9731cdc58b4dab9b562d4278ac3631e295296a528b4889cb139426f8694a96f11c421554b596661cbc59654b380a6128a160c2c1147152c66a186f2a8a71b54a2952f5a5ea0e12a57cfeb0fa952b61a3832ea2bf16fc8af54ab8e461ca45bd4f0585c23c12a54c2e3044a09e26d7c5231b5d529e38e872916e9528639194a0a94b2cbc1c88bd8a947102497e840ca9431cec5bb549fa34a1c42a4ec3e7014950b6a2d942ca9371cec5ba54998e622f32a4bc72f179d525617187d49073077441c54938e6a1cdc583549188e2127aa47c24b0e2d0abe41e87ec852f0a5c15753c3849a0bb2818d031012d4afe9e18ac3257d52362e08c72a91721046364e938f5a3a4aa44c48128b9521e126835315b63a8aa42cb3d169a1cfc5814429a8b610a4a2e518da31a2792a41c7ed0d561fc2a40c6f3025151fe9d281eea8fb0ba43ea4d7f9afe00726f4cde9103951ee28d851f0e2151e65d092490b1551de16382c30e2551d616482cd0e25518ea318b8ea8e71acc3f5505da0ba2f42a38d45d014a30cc389546f85a61ee2a36c04700921c52a35c475219951a64268cd0a8cf3aa403d54658e2a1c4416887b8a8c71e145c641ff83fe2f12a30c3531d45517e5c48b9b17a2488484f545d8e2a2b0c388545b8a321454388544d8e26147438a5449a24210229ebd3d716ed4b5642a92d4831f02d403486651012063aa22d25115f950fe226849ea807171c8a44d4b9a962dd4a018bc6a7b70b0c3e946ad8e722c6a334c2ab0fb5141642a8fa880d302d43f2880900d2063c28286670cd61ab433452cd80aa09e2928c69315f102d640080b4a4670b7c3e94a5b94b64b82444d0eb16f502d644480b5183e222492880b510ae3e64404818f0cf619dc1a787031836165c919525191121fec40280b51012063c33d8677069e4b349ed9250a59b0d3c3f88cd10b72165c02a8a9f259a028ca1f50ab81be0c3a60dc2df07aa42aa51fca3f15122b3460d543d946e2a045628c1aa873012402285a49e3b08d478e543786ca3172865c11706aa432c7ee543585ba50ce1248276a8372f6438f8bce9113222405a8809031e19ec33b834927b74f6c2cb87f0911320242ed87fb100a2222a0cc38b19814ede3ed87d1058e0ba299dc81126764eda433c86716bd502657b876915e5152e25384a509de152a9fdc361122d4f6e9ed8c46a7f316d48a453db814a337a9e1c0a305d94ed69fd8bd516261cfc5bb537d8d3a329476452f1884a1bca95fc2c704ed48ce0518330a197029419850c7808a011c19850ab881a101c0cb81ec8def1bdc40850a5883a340a845cbd127de372a7e5c6070c9e20846118dd29dcb08a49194e8b87c2046466f48c18a9e230271fc83d19cd37c611586f4987b0e94036831d045603cc03d40b58fca202405a498785e23dca446c04f111a10ea496c60903a61a62356c35b10b21f1c8dd832d0d5a24b496646698a0a063c3348643165e2c9c5928b39130e425c40e89fd11ce4cf47f48b22930f08ec282cb210ff614145ec9425218d14164c3818f0c86509482f89fd11ce0d242828c3d1be24cf4a1b8ba49be32dec5bf8763100a2de261ecb8f0e4a2db24c3c18f0cd250945f483490a0a1c945c045058b8e1fc205ac0b517222e8c5eb8bc10a9e20045f692230a0a1b2c5e687fb17d6181c55b8d6712e24df440e4505816a20045f68ba30a0a2cd44c38bc10ff62e442a78bd717d6181c1a1898d13f64c948654ab798ea30f24c3c0b516cd0f2e0e58cde816b14144c380b50ff642aa05acab70ff6200411d818f0c8602d45e18bef17ce4fc440e89fd11ce02540818cdf0e362f3c3938ce7214a2c6a05ad4370796063c321854f27c64fe46f88fcb286602d26f8c7fb2842506a55bc18f0c862c7c5938b2b1be22ccc4008b390f0e20744fe89fb1402330c71687fb11ce259c5928b37156e181c71f4df190023b924c3cb610a0a2d5c4c38b58951f339c3fd8860930f261c400818f151e3a2c5908cdf0206153c321858f11ce27f482f8b6a931b31d46618df112f9261e0c788010ff62a3c7458b2119be072420c85110a3e337c26d8349131a2d5438f87f1130e17446a6813d04ae08a4958498d8fe21734811820504ae098c3ea49738452408a282d44d0c8601a45c88ba317ae2d3c2a785050cd6199c334906117da263484586d317be448c5f287870302207454f89fd020625ca891c85b05be) (ReplayFast.packedGroup 6 0xba41e5952f1a5252ba623d46d0e261c543d191a50236311a949c161252554be33885b10b3d47ee6f38091026d0f2e08d870f079647ea92dc6f30f461e841208df10886111c00f8a7b00f632f41a493a52a5e496c6ba811f079554be089952eaa63044c0ec952f81e6052292dcd4f088617420b6c11902da337c068925b01da13cc03d551f8cde1afaa8ecbef27e220726e0c7ff17c107be1248dc08373065c0dc81eea89705f487f54338b5645229eec6491be94d4696e807aa65b212c9f051f59102267a883c5bd22a93e46115807a9db32124a868e81102e1fb4154826907f20ba2723c0251f7d38f67c88b909b6f34245da8bc30be62e4a63ec9b9220d2b7e29382f10efe1b6c4be4ad788b22b5a51ac84d16c925e63fe8b4c9283516c267492783921a0a344c87b1282153c82b858b1c8e003c234443fa8a2512a1f9c27704ea0b8411943779a562ff41eb8c3284df11c409cc443094504361738d84808f0d8c028810d26a204e41258e3d2a5e01ec13782e7193a2b2c1bb80a303ba0524074804708e24f721bbc5410f421f52137c26f0b860ddca97810d027201441b1824b0b9210fc074951d00360fcc76c847523ea1a2413b8927073a29544bc875f025125e6028813906c6092c21f80e92a3a006c1f983772a3d249e1b1843f01d20c72344c3fd063910fe1bb93512a5e01ec09c836300a238f4344844d087e25e2344c37702720d8c0288e3d189225e49a8952f00f60144902813886ef4d44a97807b02720d8c0288e3d04de1a2463e8adf01d228d4238843f09450516493801e82730ddc1d7935104de170c086836300a2051417082db00f62b7c0748139146a50cc996826307ae0cca56fc363197105161bb8f9b26a22b2c112807b06c6014413b8377075e09bc074814527ba47dc56f943298fb0ebc2e4849d093231f418e842b01d228d2344c3af26a209bc2e185c90ff636dc74884f10c710dde1b1837701a61a2418e4d5197262e945da85f31aa150ce21f801f08da54c2344c37701a604341b18ed907da32b21bbc26f0b6e170c2e485cd021a50cc22c837727a231943448ba32a472e74a54c71d17351a263448b9117d62f04911860711811a26344945f97124c7e38e8b8a8d1353c42a7868912e231d42b4931f0c0e1c745e74689a8be427c38e864f17b50dde1379433092e17341b1805101d205141bb8c492952086c18c804908da007c56f868904ed54861eb840895bf098c56f54a98b9a1a245655433848209bca19814501d24d442e485cd021a0d8c028868904ee2b2c1028c650632011c42e8dc6a86704341b18ed9195a0fb418e5351821a0d8c07981e31db12b7e1eb88388d130b9c5f84377821a01441b1814905b647dc18c8aca808f0d8c02894a900f60d8c02882e70a822b1c251843f008d09be086836300a2053c1bb94331e2a03a40ee86892a4609bc9a895212a665484a91810d1e2a07740288363029e03dc120824b003e2b7aa99c7c5094a152c27794a900f554860868f1500a20d8c0a780e92a460774137952100914d462d1846f26a1548ea91943300a211d4253853300f654be11282e11595548e8a4810d00a20d8c0a780e92a460d8c02882e70a7609dc56584a7040a11b4023468980a23cac3445527976a54965d5877317611a260288363021a3c540ee826f06ee1a0ca90868884df086c137801c8d1301441b1810d029e03a402390448d071a0c4008688aa432a7c00f543386c603cc90ec1e31e0d3d2620195270ad1100e2a8854f172d04e610d83af24390436089810d06c6014409c8f4908061064236810f2a41100e1b18051286504e6086836300a203a407981392a4a4b9c20184a508da1064a19c2db28655496012952088074b9c21f916700f60b84a92410d86c601442018e3d2a5e027ca9b810d22cd54be02883630806092c09e841908ea54bc8b38d852a6a0c8aa97c40300a254bca99424b84960b6c13b410d821a481404b5537827a100c1b180511c7a050419191f7083204340e38097080a11c4a9ac2630e2954ce23a95318a66128aa97c40306c6014471e843f26d90fce1f9844d189154b65d88bbf1a362e82a95c7ff025154a61ec8408880704f49e885cd17e205041b1805105ce2b2ca929167043608a409e85cd021e011421f8bf100a2150420184a2aa4f34242f98bb4aa4b09dc1958404a3ef028404e82db04ee02942024f4986c6014478384a7094a078c277916723ee01ea201c36300a2100c13b8e87021e092420c846d2a41100ea9384031e925492a93cdd52a4b0b9ca91c24117e15486022821b048a09d2a8fc7ab0251547608681dd1db148162389204aa373a8c1268adaaa33144c28f86c6aa2f113c5315515aa222daaa89ce2f0b1d54461ad8f24aa1b543c37980a1058e54343e8550f8de63c3c3ed950d893a3faaa85c551176d54264278f18aa0f116411b870ca7cf2e549f38bd0a4e7007c939550582be0a1aa81c71d16bd54063b787711125270600f801b003a2702a7fcb05067e2b9a9d8c1dd276153f6141837ea9f710b42b754f997b238e4597536f82be07dc1c24f8d8eee4dbc7c652af803e4abaa7bc15f070953d607493d0a9e704242c851e987ce47a400d90c6a9e32eec38e8bb8854f0a9c14a435d84520d7418d464d88ca19328f0cbfd049a34ac8f08c36a95b044ca564f278082)) (q (ReplayFast.packedGroup 6 0x2668dd91a6812f025c04c5351a932526a04dc3571e4a459c9a840998136026400d44eb8f3201e43ea84eb100e55ec3af557f9eae006aabed12107a2102aabdca55182555e60f485c91e2955de1268c12aaeb172c6225573972217f45d955718f461e8400d556f8d8a1b0c2a285d4aadb35e42d2556b8cb22ed2ab4c5a70b39559e4298bfb081155965858b6f0e722e6aab1cbeb1bd22fb297ec409081a227497e55618fee2daaaafc3471fb951ce2dd90dca8732d843958b048223355c2ce859f022204546bf91daa55f3364292513d8f3e34a2879c8430cde20d2864cdf1276d431e07b85bf2279419651e8c61144923c632c88f114793ef68778fbca0c32dac4008b5a9da30f941f390f30035336e028900b022e37fc0df81f0986734ac3c5824d17fa30cc0e3833099b3207415f882099af0d8c6784aa3953a2a8456a8ed11561273e2d89154938f0f9c00d499d85f22d7c5ab82150a9e336c9e94613909651ca00fc35b18fd00766fa8cd71ced006e00e801f003601244e78a0d0c250126021899d003e28344e3801b003a01240598aa3004d02ce50689c7008626743cf80b2941b431c830906513ae316c0518419008626742c487810165272627285668087431c83080430e5643224ccccad009921fe2dd887e8c271fdc4e340438d42431c830861300862662309d0c720c21f9c021c9d718b6010c30989c9138e007c00e801b141a0f0ca1c49d588622acc34c49c98832028c4e449b58be6154463d492385ce211466c404392462754957899d008626d48639560a55f007400f801b0092028c38a4043a18e418400e801f0036012402180a30b5e31644ce887f0e46009a491c4190146248c4e489c69a8b30bc40b4aa381462a8c9574c8990a6205a491c01d003e006c49189cf2aca35124e0c2e71911248eab1801d003e006c4e0955f05ce248aab1d563218e418483289d718b6559c4ce8805157e196440e87230f0240549395567803a007c00d804917f9558e00e801f003601245fe9562aacb431c830801d003e006c83289d718b628f41e18a0caac7431c4da899d2ac31ca4830555f803e007400d80430146242e1a582768b13162419a40c985de155c0ad810501aa0a7c064890a9f9b289432c8fccaabb155c32c896eaab717046f150c7803e007400d86a1069e431a967c5c710fd41963f386a113330cdc00f801d0036010c0519065133a1c8c3959273193a2662832c337003e007400d841920ca32d44cc5065803e006c7d592cf20c955662ac86d912f950e600f801d00362084436864328722752682c5af1a09555e27784f30d8955562df90ceaaa72e543038beea4b7496c8548bb4aa831f4caa087d0aaa3166c0e4945c951751ec545945ca8ff0d6c26d8cad28db094ca9d417b82f62072850c3611c423f740de947ea11b1dcc5da4fdf88ee382c694851328c931f63f0833d06151e2e5fe847d049a513469590a128da3a7484693ce8eff15442f987e71fbe15a20f5c7c5013e3cac35f86c7033207aa2f4c51d094d038e55e880115b902f66618c750aa238cc2b382a3030e139c6d3887900d622bc49c89bb0bd202f407183012aa231f44be40bd801e02f43c545e998ea15442b384e712f610dc217877f2aa2038c05e80bb12fa1d442f4555198ea159c2738c2515be21a2aa7c5bd22a555361a4839aaa83151c03c82e89cdb2a5c40092f09b670e2c6f4439ba84a317c157839b16ba36cc7368b6a9b67317c6d98b69100a317c08d9238a31b2fbc3248bb48737550462f839b16ad24b64038b3e8737509462f8b5d18be0abc5b58c5f282e36cc5b482f9125a258c63a896718b626444f78e4f0d2a204427182a3231a29a450f84ff0735463662f811b1b662da44039238925b317c4968b5918be046ca0b87f11b6655045b485b52a9a15bc8c680d313f6506418e554d96be10dc5aa518da7f615bc06988210786337c75184db14be362c8c6492d9b66317c4968b68aa8b1d342f1492d98be046ca0b9541125a508491c903908b22d545af8b57213e10dc831d06312e124b6a128c5f16ba317c08d9417055e36ccaa08b6905f22ab45348a1f15ce2d7c5b58b572a8a1a644968e6313de27f440884ff0ef243faaa5d0f508315526129954795b60cb2aa2c98f18b62644661881110da0e2c1e1831b1d46136c66f82052a755506a439540aa87201c5de554198be046c67c8b5f160a1ce45aa54178236317c1a48db3282e0d246d9942518be2d6c5ae953f8bee2da2791cf2317dd54f65cc8ba50bee2e5aa9dc9e501964632606cb87181a159aa9ccb990a9e2e1aa9bc64f10da318484f55358cb2427a841d083100235a2a99d4770fa552be24091811d1535a66b4840317054bc65d58bb50ed22eba949cde70ad6496e5bf8437179d3ae62a193b68237353408d4e8b8f421f4208dc11b1d164bc43884e8b99ce215492d811a9ad3100c75c43cb96d217f45ab411b8236339a0b6d4771ad1046ea3683cb02360464949411b8796027c41e8849023651b46f8807b0de61134276848120723a2c0b6880a879751b462383cb295d54be05082e8a95f1c4ca2687a30035311e38887a128b90f2e08d83490e1e09046f88c5f079603ec167913487971204050917e823751b46ab8c470236517400d8ac308ee51dc3ea87d310aa3faa08dcd57048237c462f809d0236) (q (ReplayFast.packedGroup 6 0x1f6c3fc86f30fee57943f587bd093a543c2de86b304c9429e16893daa093543ca8686f49ec316d423b8f610a3e56627c1c097003603ec22193cc9e7f07a442d840e9837027460d467387b20cb433995cf106a46a43d28ac304ae0784102840d248a40fc3e786290d8919ce9de920b0d624b22264c2df07b61032147c67316020cf45708f37066e4564586828f160601341ec90a7161e3cfc25bc5570c8a17dc8828e3913de27a4473892f1f06346a147d159161a19cc5878b01067a2b8479b8337079a3f7458586450aae0a3c3fe8b1b0bee12dc4b895ee896f330c4bd88110bca0e2c0aa8388851f3cdc1e6833716020cf457084b72b520a3c89a8e87065a006cab8825325ae0a4623d8710851f0cdc580833d15c23cdc1e695a91fba2c2c8ac8b0d16260a3c264829104124122264cf37079a456425b867316020cf4570833709924b5a147c2c9051e41261999049162a040c58e878d1f9913265898b0d1fba2c2c12b83332092040c0898b1d0d021ca400d8b070a7611b47e687810f1a14842648b14a2b319cc8ac43ff8faa0ffc3e855f1962a1da458844b78ce60cdc79b8b01067a2b8425b9159900201344048b02896f2c048ac8fdd161e2c34585864516024564af895f316361fdc02684b6abe727bc4c985f70d32204471c81cf071645e458155f191ce57be7d08d1a8ce72c0479b8337067a19cc4298b1b10b62c5c4238b1d03022c0c40391aea2f310148bc8075054a0e244048e8722de043c0b8467395c207a4580867322b21034204915905570aac8bcd171065945661ec83cd163a0604581467395c207a4905867322b216fc85e82e5081a0f5c00d853d1e221b1a8accae103d219cc7ea8b1b0be2482c5849179003614f48ac8103022e2c2caf8807900ea0b9431f840f081a20041c583c3163a57bc13f55f19faa2c6c95e8b0d2be210241c5819f1c660f044f788e7144a200c58e55f187860f648328b1c9fab3f54617515995c207a49059179003614f433985f116022c6c8ac8409081e0f0c1ec83cd05ca2c7458192bd1c722c344f48c5b147a2084585864326bd456658d8ae103d2482c8bc801b0a7a19cc2f8838b22b20f0c1ec83eb163a4974af7c7811c1945660cf8ae103d2456420651799d0e2b828acc2ab22f119ce0f4920b160257bc339801b07ae044c204840d055645642e48a7b0292066c8bcd16f078145660f48e7b22f119ce58d81e914262a8429e8f8b0d921b1458385b30b7e190c3338673161645645848b0d163a17f4af8897f13de27f42f285e3102228f466c84dd035e2492af8c96711ce159c2459534abdf07a49058e872bdb006c29e86c50a3e3dba7eac3b11fa957ae40b83eb1e21482e16f920aabd307a44288359075e103c17294fb985e577a7c5c1e90b921b227a0c97713653b66a7d84a29d1b2c9c7a0864f10022ce2705c7f10fda16c4430454b8b6a382c23b8d290a26152a309cf8b0bc90996af488490fda1fac37986f50ffa205c7468ed908a6184c21282650e2957a64248c6caa1b5434af3c2a905d157961208c5f10921fac6f891b52a1e543417455e381e6578a8dac84f185e46d49db55e3868e0c72af0c0ed012d577e1d78c88abbb36049db499b892a266a309c6f5109241d464d94252b82094c11682ad0552205c30987daab9f19ccae7436186c2576e2e587f0abb3040c7e655d78a3e1a0a9bec64926f9575641f87eaaba73e4418d55d18812103c16282eaab9f19d400d55cd92ee247aae5c51b0392006aae4c3452a35477e1a891de9073439c41c55c7804a3662ae2c5bd1889570ea1b8b6a884f21645b542c18fa21f4c29e842705821d7aae0d44d299a1c523cec79b0f3a006aac7c5c710c13c4e3d58f12aa4f0d2c69744d788fe51ec26b50ed813e02841f44ec5a1da3ea20f8c5cd00a203fc762802303e2027c242854aa8971ff45a2525b9fae2d9273bc7731755368e4c9899112ce330c9498da31c65313e404836d2b820d943fe8e09189e3ab448b8a17154a2ca45998b3716462b8c2a886491bea264c4c88967198615a44098e3301ba43fa627c7fd10120db4ade958f2a4e313c6fa902725d6290c5f395b712ce27bc72790ff1c65313e2a889931322259c661897b24b639dc62788131c661794562944aab1f2064324958f211a2ec2ae0c81916421ff41af95bf90c21fb2adecb7b21d62dfaaddd08d175556e663a89911bea4fe45aa401d97aa2ddc00e8bc6ab6f2dec73b8bcaab6b1d845d555b38f0e2a4aad8cd9d18ea264496255af8cfe006aad6c5bd232615ec86780ef81de025aad5c807266d5476a8e8bd8ab53043c19755a791ce259c6b494c91e924bb29a9cb95170e2e149a99078a7db0d247cf809d038e4fb2ad2d3a503d930562a88de70ace204c06e80d71829568e3ca83c5103d4ece42d93b2a57f2014266875ea0031b54800404387ba0f6c02151a387da468a176c2ed013a4afaad0c4712b3f110424f559d88fa566e2ce866d2b331684aa8859ca32742f48c955978dea1bcc115845100f5565607c862d0af5564ea3d945cab0356045d5559196e619245c0558f97a22ee43248baaab1b0f4400d558b8e224f34a32558997da2e8c7e68bb2ab0f01ec31c82e127155616389944d0f71560e2d2859f08ee1762ac0c72f176139ae0e58e6aa937213465754998f0a2f92478c55711e1) (ReplayFast.packedGroup 6 0x2e3ca008b33197217c40698be50fc22efc72a8c9912c631d462d892f132225e43fb8be892f350045998cb9075e0c6c3fe8b4d033a17c45f287e1199a10c48979273045608a4312807b162e2ec426a833f0e8219247fc8cd912f149ce5f28bcb17e21cdc7518b16a25f0f0c650912e94ff0ebc18d8c2f044a1ede1158a7e819749cc8b383ab065a31941fe82c322e2573c8d38e2b04c620d4aab87ff0f6e2b0c9e680cb063d49ce196840705860c6c13191849c1f0d5c96e4d3b8b061a34322960d245925e65688a8d15664dea087cc7f0b862e3c08789d7110249cc0818c5b13b20c8c2c192490d1a383c0238b330fee2fa49168d3b213e26ac1268bd512f24bec7bf4e0f869a31fc2e18b8f021e275c44092730206316c70752738d1a160c847952d10022fa2707c5830d1a0cbc1ec8be9245a383a850c5f3225d12deaf19466821f0c8c63f8a3517ca1f9c19b810f008e0ebc58b95e306361cdc5e5822b28cd043e5998c7f146a2f947d58b1700a2160c34685c306461fdc91687e7066e492425b8113021e49cc850540185de25e2939c24d0496513493950a197e21bd410e8dc78de6110c04b44b797d234bc5a682ef23922f547e08fb2864731fc2e18b8f146a2f94346858302462f9c19188011762581c322897113b2415c3f38103066e319469784b716650c8e3468c7f0b864c6c5f3858324922e3c2438a3517ca048c5688a8d17d248b442e8e530fce0cdc850896313d2263c2b488110d32034c181838b039e2ccc6e383230812011c92dc2c52309428662d888119fa372c4108cd9213e423c0d987050d11394e4eb94db18b6336263fcc7f1ca5403e1518f7a9ca72dec51a8be50e822c5a707cd2f1c1e4c2263fd1c718fd062e0c1818b0d3131fe5bd8a3517ca1ca45ea4a35946a2f548368b7b1f722e3c0c78bb118fe16e42e58ba1177e118434285f30c8a25c44738c751326377c247c48f0d2931fe51a8fb9031e2ec45c7906d16f62f548078e5317d256a41aa85f30c9231fc92d500f946a3ee40c78bb120da2dec5ea90a112e2403c5d084611b4a1a145f495d5177d428663a8a351f72063c5d88b8f17ce17f42a8812315a22a34521960e9ca7394c5b240ff822e0d5453d9401214203fab07c0bd0ad158364008bb0a56303dc9585605900a2ec225bc4b71699394e1b38e52a18b27ec4104e7d8ffa4c2251ac6912c0a583451a90c514ce218251ad1db2c0a58349168bbf1cfa31d44c8896312ce1a445f48ba102462a345c792492c1e28d45f3560f9102423c62d8e4f0c0e21b466c8cfd0d3206cc559560d8d2221645b250c5946a1a4273ecb6506ce43143488b65109a2f9c8ed8859177e2e845c780731cfa2f2c21b90b916f539f6348884d10b24c6c5c791db2c0a48b45df8be7174242e455b8971132239f2b05c80714e55826327860700e6258c63a896718b626444f7882119b23d7c408865112495816b028a4116c9581e5c78bb117ce2efc2fb8ad1151a290c63a80bd1e9158164208b64ac0711f4acc51db86aa16e48058bff2c06297c8ed56038b722ffc23f900b0396432aaffd471289a51ecaff5601a3720f5c38a95932bff0cac8cf55fd875a10128edd1db0b363a72afdc1cb28e1421e5dd9087178957e642b8ec2abef16ac7c387f106ca2182afacd8307ee469a993d5710e2d08ce1a982329ec33d8469443bba90e063a119c3bb1b060aa41195307a64e4c1aaf9c40f080e06f451655e588fa1c421dcc19b055a0c641dc55b98ec62ebaad4c265265a2efaa85cae716420ce458253db95c62bfc0c08ae49c4b3894719538196ae36745734f679ece2ef28eecb5715ce2c848ee8b5aa4b3496423f8dce9ecf4e045c642eda86651a45ab943328d20bb40c78f670aa22d6a7b3d4112866273ca3482ed031e0904a8595a92b723d9c57793db1f5156e659485f3218156a6a8589cf282209045788b2b1ecf037c7b3550b939e51a45ae943328d20bb40c78b5b28d2542c7d453f981a64f428b0c8cd0aa245829edd43304ca063c2a885f3119a3f249ed8af90c923f5c9fc8ae8aa1b1924764550b84ca17cc9ed86492b722d929edc83716d54e0657b8baf119a2cc27e4caf5175a2eec7e48b2ea683091c62c42eda8d22ff4126847f0e26504423b805504ca0d4c17652d796d22d5ca6c8b5ca23f12cc88f526d85de257a79ccf3915c13d367a685e295070cbc1968a830042095a8f4c62f17f5456692c91e899df172c67749b58ffa45624cecb710aa22db2424cb0d0aa22c2224ec07900ea18e49cf426590923ea442487ed069221243f6834f10921fac13285bd0ffa1fdc936426590921fb41aa88491f5221243f6834f093a2d541328b5f0e722c1224ec8490fda0d2442490750fd616d43f683370ff21ff43fb82651f5212746088b3917a22f1408c8aff163a26d45ca449d866e0d3c9c0849d16422c145ac8b3b05de267290ac09f013a1ef24dac2151369127624e86cd00c22d2a8accb0305de2c0284cc9031cc903460688096893b4264596411996a60bbc59c404582320112134d50b172908f611e8baa84cb21243f5849d04ca1bd442487ed04d20d3c824449d84ca1bd415486f3109216f461788172bca1fb413483f9045a4edc012921484cb21243ed87d304ca027416982d10de61faca878c9b0b7a172c90a8023268109964248f0f0fa6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c3c5561dac3a2d4c59e9615169a02c459f91f1225e2d04b0c8b450c9e37d44c9898f11ce316c84f845928261c42b10cc6d1675587e5a9961da9162ceab0bd6150e662d326d5cab71321221e55b8991145102c659d8c6f23e244bc11d8b4d09622d144438365142233e465b8b53167a2d042978a291a56263c3c080b0910f08ec4438bf72909221e6d58886ab37071c090540fa36e1d7a8f8d59b167e47c42588b3aa3e3585cacd8b3f1676503c5a8884d11d647c43df9484a81f2d142fb8b430ec6503a8f8cb3b2b362cfc897836519a2395c67c80551b0a09348f8561b840a08b2acdc5632c361a342f9959b260902462b580910265586e5a296199fda2cea67bc66119ed44be8978b3f031e2d0cb0c961b0bfa17cc5a889a91689586eb0d8b3a9847367c61195b2ac3758647f4834f225e2cfcb0d8ae5168a585cb0c818f16862d246598e0916a62d04798825f2b65586e836961881ff16e407f512f96922cec1a7823b19f244bc5a65619969244bcb0bcb4d2c2b08ec59d4c059d9227f447389a30b26301468156038bee37b63228ded133d566e3fd8b42aa1307a41a6840ca33316d465e4edd88763b742984d2d85ce21141ec8c6529ea34b40dd9198a9eb0f6498a549f9b0e2fec37a8817044e30ba8ffc36323fd52761298044a723183c2738cb8a6a319540d58698a043195481040bd98ea02f46f3529b87aa0f5c8dfcf0f01653d661a885b719b53a3e17980d9061935ee07a86f308a211247ac807a98af1bd4acb822b01f215ec31a90ef10150c5e5f2831717da1fdc5f587ff18ad197622194b68c2b0784362431797ca0c5c5f88e8f12510c5e40c8be50cba2c6439f8d7b062e2df430a8b66a28b11dc2d7959a8c2b37c4a338f9b1a9a3b1caf04317903219745f28b190e4e2f5c39f8b7d0c2a35ec5c88beb24e220145d99573062e2e8c5b383431a9a45143c087111c6a11d423880fb206346ec81851458aa2434e6b38a92862f11dc38a8d2905a237343db811f1cd61bd437985a5065e0c5c22181c501a135ee94d91be8cbb18545c891bf06da291c5488be515aa3a3c5eb87870e4a2df46bd87f9100a2fac5d995730aa22d9c1208b3521a60bbc1c889ef13e637a470689570cba0f0c36a86d70696270c197886b020645126bdc24117ae2f7c3698be50f0e46fc59a92710ff62ecc2a88fb70c86351c32c8ba316ce16bc7808d7b28cd434e3fc880517d655cc9604e8fa38e2d9a30acbe521a62df4a7587250e7e2f5c58c8e8f1a56185428e94cc9f2f464c7acd0e301d53a3e5f290d316fa53ac40c91bf1d1e2f945be873f16321c945eb94eb1a5618543c5851d28dd3a3e39f8b190ff220145f58bb31eb2169c5e08f2f0c9214bc747824116693d663928bd70e7e2c646b08e931eb216842cf91a503963e5a7accf59236e527a7acc09f2c063d62869cbf721a549ae022924b82c20342869d0d317be1fe490b50d397ca1d8486951bf97ca2d3c3fe8807249545661a8951a8c2b2f5c39f80af0e2915262a4850f0c293e5e392873f17ae1e2c58c4f498fee54aa627c68d189d03fe8ed80fe9b8f158c7a444398ee610e2613c7e500ad05d6132939082e318aca8440f18fca4d4204bc0f1012d059e0b3809682c3058404b416b82d6025a08ec11d012d039e073809681d703ac04b40e981d2025a066c0cd012d02de05b80968047008c0b84021804205d252fc02102e10486010812081db168c33c80ed0cde19fc33e91d92b4a029461382c3065e297c02985970b36025c4158d1d081a3abc7cb40ed8b4603b4613949d065e047c00d8ac3226e20d46e393b5108a20f47cbc2b516cd3e0e7cb8b1a856b0ad45824dc781da527452f85a30cf2371a613c2290492408c8ac832e81db168c33c809f014203b423991bf1f06309c114825681db028404f85a30cf203b408e9023012e08a423c825722f61c428bbcaeb15de38cc57e4f2d961a17f458443bf87962d6a076c5a30142027c33c832f1e5a31948cf83e31f3e08a418d8679012e4f4407687f724d60efc22991769303260471945a3aabe045c82283d907ce0f941f18f2d014a47642d1919f2c2a095ca7a8096ac2b088c3fb831b24d642122d1c4730b6e168ab09c21d04e15846391960f8e562c5a600c051180158362fd8568aa3b2ed45e18645174940968128afea31b4634a8e5607aa7e3772ad4cbb1175a1c945b8558b900e2d0aaabca3515f140965748af1279a4092a96c0d31bcd536e5ad855116ad524631695aca89b088c10553cd95e21924577525b881e496c204537baaa62f1297dc6071b394b7660b8af4a4e7297c7158096a25f1c9459e416982d2025a850cd4d2bc20c72610c54f18421f9a6adc199081535262a78cfc9973153c6a487e6864717242db8bbf06462e8253fc443292125e60f485c90d811ede00d87ab01f512de2d78d5a804f500459987b72bbe50045998cb901a62efc0138b8f096e276463a90a11ca912de5f2940116660ebc18d87e712f208ac1148b17067e1d0457c84b716f525e65f28bcb17e21cdca8d8b16804f500459987f7075e0c6c65c8be5247603c43fc8af912f21f9c19f8b17043608a404d802729d62fc422584712b1525e65df9401166632e407c87f717d2275c62d87fb176232841e1959724e51edea008b33075e0c6c5f28a7f12f231e496e87b692f3) (ReplayFast.packedGroup 6 0x392c91b870f0fa2216c91c470f877a203424d806914e61e043cf870f152e0cd41e18c509c9715142e388552b8a392a1dec3bd2471392e2548d6d0d7d0ef61de847108ea116408183f70cbe203424d806914e6385c72592371d363d5c2a2885b03c207243e886c50fb646a43c082e5152e4af47e692f09d37040c32f8a73101a249c8d48a9705223a6a725ce1710ae0d3c919949d06590ef61fb880d093601a45398ed90226014c38887150f021e7c194880d152e040c32f8a731c964b3c43f8a21246e3b3c1de842d19723f342f8930325e1392e4068a9714e60a447258fcd0fce4bc491b8cf92c513b666238a7287ef29cc23b8dcd07ee047c9a543f7901a29cc1fb849b08ee40ec029940900d20c1c2d285a11d9e190c2d785b5269248dc30387e713b2278491c8c751c5a32b434a8de50a46037c76c43f788ee373473595710e2e0954192832b014a38248cf956d297e14ec33e885f07ee1f5224dca73058a0d2c91c42c5849a43d47518cb5038e006cab882c5286a126ca4750bf80aa3272821d04313ae316c40f83c316be38543a095f0a08720343f383372a3601a2707c84526c9321641c8781101a200454b934906962a7c8fa865f1b9627f467d94090f7a144c28e8a7305ce476442b92372086305c8c58de5195a32141f7831b04ce129c707809b0ba5383e25384a30896174a41cca9f069629cc1738801101a57e491b91d90faa216c41c8e0f2c6a281c2d280550a1e120c13c854726e6009485f4e0fa6925024291880d152e2a7c1a58a730cbe410c148918b0a8214ec70b80490346534460b8de522ce229470793a500f553464068a9713ae278467d8c5b110238b47278cd90d2a13ec2748769143a00d45e9483994e60b9c4008a9f2bf2476442d87d5101a48dc1a594d12086462c5658ac70a76091470b8049008e20e2821c65f101a410c54b54d19a5e5344b1ac67b0cee006aa68cd0f269229cc406900d0b4a1f54767850f24ae33bc6f28e69101a44f491b839105de29cc30387b312a238e488b94090a9e15444f992390cbe4bc471682e7022e2a7c8fa87d50a461a543218a072423462ca5394d0a3eb20043de851d0cee16928ecc7d31e1e1ef289eca732472215c406921100d257c417c868d2c725024b1a8801227a4bc48ec865f1f0e47d2b1cc04d2c6f0d9c6595635a4220be4346804cac671e7c695521194e650dc91c51f591a63b3a8ecd3490bee37941c882ef14e60db42ab91d923ea462c3f9955b281225ac76751f585de48443b489ed17a647d448152118aae2f245e3899f139625c28ecce69242144f6539883d2692203440092f10bee37941c882ef00d21e7c3e887d30e221c4c161850f009244f432f896b1d9e451c11d9540a27b1e7c89e91d92c3e5502b18c23b14e558be28e87d0ac5b3a2488b562b8bfa02f2b14c80124df063caa6880907763d1602680b09b172b145e4876f146e1dc440687e719f64d247278da713c238b44eb888118b629cc27d8d8b2c522a5c29188451aa939b6327926f1e8913ee5e4876f0ee22b1451b8a730f7e2034727806b1b4e2574b14853109f632a43428e6cac532b145408bc9101a1a5434e85f703a24bc44008a970fc6372ab13c2e521793d5e42d95711eae48ca3e4c34f1a5d1846af8880d00d2197c2a78bc90ede1dc45628a371502234c1c882ef25e205e44b588011206241c3088a97183233f44e187c8ac4305ac96f880aac3f0f748d4534baae2579408e527990b619b43389233aae248cc02451bb86a2045c65a5043901a362c03483371f4f121c39a94a72a362f1a73dc0551b05362e14893490fce275c4f08cfb18b638b47278f5f1cf610c46c54e7b85221f9c27489d718b620743068d8b0f1e1cd45e44d8b8fce275c62d8cd9104227847168881143a06ac0d9869d091a164a50eca1d17921dec51f4a1d8ee21da4a1e42918b06193c9a5406982520cdcb0f92792c422874743957100d232b489a832d003604f6129829126d901a60948a1d2c3e01a4af8813d246e49e4b108e872ae246ec73d94bf1b1539ee93c8069027a48dcb108a1d237604a4b0f8e872ae20fdc75d95f11b171d048c54a1d827a445c91b439b8b9239ea0e0c663143904f6b1092792c3e0cdc09488570736378c9f08fa7016a07048219627027a362c40583d909b5589e0e08c651015410e8219358ac4301a4af89279066e04a46f2833b18ba48da034d2792c3e04a45e78b1b00d22cdc19d92370fe61ce45bf4069979e49e4b0f8337025201a488792369c2f0f541eb801a99df46ecaaf40698fe6215c1cd8b7f1c2e3e9c5ec80691726385c6778ba52a3a36dc6fb561fac3e48e4b0f94092be20cfc91b823b0251587e58d8afd067e48dc19c8b370252317c5b4561d90b6459c204840703ce0b9403d5619ab9e20d20e0c39d19960d0c1e68d2f065a07041c482c904120a9c4a241c1ac32070452f5619819e07040114d95908e3652b0bc5a708fe1672a42c1ab03ad4ab62d98bfea3e307a442d8cd6a25f216c7444e29a1fa42f2058d615016238a495640b1816238a6b10884d167502c6b0f8b51225e41b4572961501622cfc8f88aa914ca2064b0c8b451c4616d45a09241156e193c6b38971132221b466c8e290862017a711ce230fd544be8979487290a2d1cb0b8b02a90b5854897961d290a58961a98c32ac47)) (q (ReplayFast.packedGroup 6 0x172c41f87f71119256e7d493b4929b2bbc06f8b84911b20043f6833706920d3c8ee4839a61202c440c93f5253117a60c08b2084db17a43de41eb84da07aa32dc5570cb6041c2c7414f81d24db40a747ef88de567a32fc66d23d5184633887ee88cf0d1c46a4291809a202405841eda472203400c9631246d04be40180b0803339b400c94a680530f6441a40199c964d2473680291cd2203424389f7152e006438e8bc915022b1491a812f13b2277c4eb89e1135a269462d8e2d1a7a3b247ba86490caa07b4a04829105760adc68184670eb90a463088a730f7e287444d860d129907b601491170032197c0b78a72831703ac0a7412f8052445c00c865f1cda29cc1a587e702de0b646f2812f1c2e4dcc629811f009104be6f294091cda1c745e48771158a29cc014911705ce1cac00c865f13ee203454b84871c964d2469886110f7e027c05084f70a761f5428f851923d63b3c90f818b03da074c06e829112ce22fc6f38e550ade4bc482c888d23ea040c09742919cda29cc40689ef13fa4cec7ba838b078622920f6ce4b1cda1c7490f8ecf17921dc45628a8113ee203454b8487269234c430895011b4e24dc148812d03a2226c41c89ef13fa07b241cc9671caa15bc82c843a8523121c3088a730f7e34c4736871d17921dc45628c1912b614c46d38e4b243e27dc01492351502203454b934922ea1a7c32a8991131e226c6618c5b03db4cecad190fe8317073c7428a2d03da17bc0bb92f118323fbc9be416f8b6e0144a5e8e0303ba402c795801a8033392c40689f7152e0a449a484871cda00a4698861114e61efc88b871d05ce2f2456292350ee23b247818a01066e38b400c838b101e062c51486991832073c4ad84050a6213dc70b4019901a00a472591171cda1c744fb8a9726920a445e48ec913f6330c53982e70b06204499d85f10bee4bc441c87d5242a575c6be87bd0a3217bc404816f1c92006464248399a6239b438e8bc90ee218445628e4b269227dc4068a9705223b244fd8cc31022183460c8da70bee4bc40149117246a3c0c4fe8a011c5a24644738337150229cc291853b0a821a740e78a450f9620e470b933f020644842c7859324aa1f846df8465138653f2522c2e71d864764169840c93ef392c9a48e6d005239a4698861114e62034400884525e217dc4fb865f0c8a281c3f391172c5a0cdc17385230a761a5402189912832101a503c6450bee3bca4fbca73108a00a4b168a7313ee4ef429d801b023e281a4fbce4b2692203440092f10bee29cc4228e6d1c1e148c2888043148a197c4fb9042948b190c2c186830d2a06fc4c9899119f6330c3f38811066e2912707ca73108a383a779c9d913ae278466188811c5a20441518ef2a08719f4ad74ef392f6155c2c7818b0d324e4c4be85e5034e030c6d3837523d93b6685e8f189d370d0cb0e4e4b94e600a47258545242139e63018ef29cdb00a48d54e4b94e6216c707c0292c5927de16f89f69b173c4470b4c03a17a457a4fbc7a70fa521fe29e8e0e89370d5c17383d91afa3654b0c832d03c246721fbc1e110b61f3c2a1957c877b19d4b0f4029901a00a41de8d2b2be20fdc24d46118ef21dbc5e444fb877a34aa0dacdcf2bca04740da449b8e8248da1dec3bd07ef58c491c43bd901a29cc3cf8a970f0200a491b8735208506d638b82552ad900a6539918b005203163d08c028053462c1de849b14e600a4238871128ba1e7c0da954d018a013405883e113ee0cba062d2cf018a014a0dac80d14e611c4388879f152e1e04a2e83f70cbe126c0349237036a50247819349101a29cc23883f70cbe126c03485450b92127cad0842d1d9e32e491c85f125b506d64068a7308e21c443cf8a97246e0fdc32f8781077a126c03481230fce014c4ec89d718ea316c6e5881f26920f0c510887f085a3b3c6259239195a3792014ca73231600a40da95711eca006a0dac49b036a014ca0483f7101a57c453984fb1bca392c73c92371b1621fc76787370c222d1a6c5c3f7101a126c03495f1182e276491c8d111b161da44f68b4a9b174d2432f880d1cda362a73cca73259e585489e93489c970ef41fb865f101a126c03483e1065e2024401871125e22a5c3c0870f246e27de1a792388e1f1f9c6318a9289f713ec1a1923889f72034539954d246e0ef424d8069065e0f0c1f38a970fce275c62d8f93103d06d61de81b509f60cba0dace17247100a68c581b5005213ee1a6923888af05ac1c44029901a29cc22c8029018a48dc1de849b2be20cbc70b873716bd031642a8e7880530ef41fb865f101a126c03495f120da4d24091880d246e1f9c4ec89d719f6344462d88810d0a4bc44008a97052221b46108e4f0b26162c1e1803d018a00a40d981090ab20cbc4598347115621ac6f280e513ed06d622c918b07ee197c406849b00d257c4a0481b52692115c91b87e713ae278467d8c5b110238b434292f110022a5c148873709f5115e1fb865f269229ccaa68de508ae556c91c4457a27a02c44068ecf1012153c97d92f112c62204a9a8803152d06d624d805314e620342a28e4b0e1e48dc0da85c710aa571402484a9037e483c22b470f8c8629cc2a28459077a0fdc32f880d093601a438787d110861f9c54b89d718b62204410858b0786155c19a92f104aa19ac0244e4b94e6151424d8053101a) (ReplayFast.packedGroup 6 0x4d942dc93ef172a3564710900b037e146c86553efa6ca109c2b180ff1f964d9684a9364a7b74f9c0585365a6ca109c9bd8bef16d62e5458e834f047649549f78b3927b64fc600787f0a7df2fbc57f82f90672037c40380b102324f9e1c886f6a7b7063c402954d24a930e67198c391bcd4df671c8b38a6cb16ac9a7c8ef16d54b3e2a192cea697201c0f6534990aa34727e2c23b16d5109e2138fc4a3db47b44085303900e02c28e6cbe924aa1fe48e652cf8c521a3a961d2650ff2495295ec85900994ade2fe86591bd14abe9f78bc6a53f028404e868aa51721646684107820e041460552859a56360c16393c2a4ab2f8c84a92849da33b44a305201869e4334a3584711c2e44d4196832f293a006a8e7c9350875442676891a6a12b31bc5b55063a0c6427a742d5b917691f063e087f7207e3a143e0c7c1207f0d3c2478cf519664a8a7e5c367122d1f062478fcb0f82473c5b14fcb891e5582528c8610fd51f062478be929162d92355c35b1965123e3e0848f207e2f9a247c7c1091e4b1c3c0925520b60d3c88494630f82555c40c848f212a037c9638809142a34bc52881030fe2003c6f38ba112c62204512448f901a04a440692c70f021c4424784252901123e3e09109103220341a4848f1c1649245d08cbd19ce21842e386b50d564b1c3c0871108b23534a1694630902480466f92e723da3f2a900d10928c620641e190ed101229442fe8d6714793f2e08180cf0b2217bc4b88a51198638ca247d2c70f0238d46a68cbd19ce4424a3187c1146a206499981ff091e3f2c96183ef195a047402280fb0ba13f2e06992e7195a0f0cb008fcb1741123e96387810e221f0451a848f08e21742884d05b2402544488452018f82555c40c905b096207fc5ee8ad114862a3484a9201132627bc4fe8891204233342fb920f969a20245d852018f824b1c40c905b096248045d0922d069e1e04473920f08b2164c0818d2f24ab34ac984520f9f264b1a900cdfd20b54426acb8a728f871f0c514503f98de416a7e1c4591dd529465d88785175d27362f995b6933b56d45d748498b7a273231bd53f16b512ae9f88bd8891f1e04af292c6816b20048fa85b9031e3d843fd88092c4a2124247842d13de259c94384ab171e4c242b780b516ca034c31b48498de607b205ac349016a382a31bd20100dd12ae3b18b150e7e2de2247c5ab101202c42d8880d0b7216d4408838b100a4a3c95b8129016a01bc52886f2801f003c81f443d8e7e2c32007cfc323ea16ac2d885b90b6a003c21e8aff279a2be45758df5132626443b1896719862bdc6f3881101a60e2c037880727b510f62d585b50b7216c48fa8fc3001e442421e8be9171e192425589671bce3794069806f071638cc4f98e2d091d12ae4c989ef13fa2044151920e887b16ac2da85b90b6247d47e1800f221210b421e86f327cd10f6297864920f2264c4c88967198625ec408877305461dd421e873f109110f61c580310bca178c0be841509562ad421e44ab919a379c069806f0e7e2c02007c80d0c6e2decac88b81133a2db4574800f0956264c4c88967198623346f38811164630e606991ec801f2dec3b1800e89572d5434a8523085a30e44b388cd1bce2c8c069806f0716459c71989e9125e12ac2f14c3992fe1d8c3b98c38801f44245368b7b2b22288c5588b81133a2db4574856712c631d44b38c5b125e26444f78e4f0bba178c34a902110221dd427c87c30546369c41288c51b1a3ebc25c800f02b944268848b8f24231cfc58451098aa2159c4b18c7512ce316c4c889ef204a2044151920f22122c72907d0210c9237d45468a43255d40fe2da8b0d17621cfc5b84c398c92178c83c8df509ca105427c843b187212e27e1c5b1177e1d8c5de8fc30b622efc3b18bbd161e16e457885ab170e40fc5958c2d100e0ce425680b0a07f16ac2d88b870aa22efc3b18bbd0b061dcc6b987750eee29f45198ac1178a47d440685b90b6a0d2433c88070162483c9088bbb1f3e40fc08e822b0de6359c2238c69103e01ec0bb8faea423201c1a486f50de6382c11592a12c02136c66f8a55023e503a907c349177e2f143c08787177657943888e0b023a11fc9b951f5901a16ac2d891f52636483ca1d40b5869e02d404f811f26e502d61a780b52b4a4844919ce17226a006a908c34f1012028433b847f0b4a408c8c2921123de14642f780fd1a4a0eb40375211869e2024a3f95fd285a4a7a907c5b10b56201468451f58b5616c48fa8d09016a505c14851f59a12521c05a51ed871601ba8d5cb7b17ca1ca45ea8bfd08b2164c47389fd2317207489ec7811a550aae1ec834d03d254241558408841f0c7c115820f06394186322864f20c13bce072800d25153b3e2308b549c8751d472187d49d0b2da4736cb651c971ffc9264e379c6e383e63c83b51c1d38de3798e3701f211446f8807a9c6f15ec2bf8451089e233c5aa831d102e0c843f4822916ce1d045824e0f98f208ac1908c79045615dc37c4e0380f2024a6f2cbb12aae23345994dbfab722ec2698ce372082322a642d34f16bd320e301889298a71ffc0f6483f907e575260ac1e100352a5e0f68bce948b1b2c21b8c8324d920fe401883e945b38d4b0c4a1d975e2e3457b8b31162a0ce446942eb83c2102420683ab05d527de2fe8c14911b1fdc5ec483f8b7a))) (q (q (ReplayFast.packedGroup 6 0x93416a4a679a220e445dc86f514ce08345788e650672521c5874d9399862b346c98e491f2e36e411d8f7d177d3e5e7248d93159a330c1c8880d170e3e5c36f880526753e5e66183911a222e2437a820d1cca0cdc3f68857254939267f68d93959a330c40682f906da4b5c5ab8d1107220bbc6c9931883ab1d8c0ea4d9390aa1fb4aba83371b262b9a566cd1119860e441778acd170a2d6c72488591eda2bbc0bc8edf9f522c32724c80d1b6e38e2566ccc307220be41b68acd16ae08ec40c880d10224acc9458db6959b330c1c88e3294130cdc76f48fb955a282456a823b11f5294e851836505ce17142e092cc91f7282456a88fb156a330c568839109622b0414287631a322af2504cd1107220bbc56680d300ba016403f808100b601f4724943d061e08445298a091232330c408876903da1b9c4be8805157a177c7ad88f9050d2b36688805d00b201fc040805b00fa3924a1e93b91542330c1c882ef1f2e2af41428ac1205a0cf45568a9d22c62ae42ab897d0d961b345648acd2aee436e3b98ad0a05b0e446618f97157a0a145608d1100ba016403f808100b601f4724943d11f62ad41778c430dce25f42ab902d15713e5e7248e4d900a07b2724c8fb156a3444661839105de393407188110be23e5c030907722ba020403f807d00ba016402d833d155a2a747248ab1238e1ca4557507781a63ed41874f9799860e4472688110be223ec55a8abd197e0cf454e85bf2aaa4ea47cb9152a05b45b446b4e4d91f62ad489d85f7158239345688bf70e762ac2726ccbf06760cf45508aad153a343e173885b2536542247dccc31c72344430385fd15822af407188fb15aa343c06f8a9d0b96311472681809a1f0e44177830b066e343caed8a9c9a1f158c0c78339290e2a8247dc5fd157a181c560839105de1ecc54e88fb0a9e343c55c48fb91f60bbc1c885fd1a2231d44be907701b20c3c10686e7205a2b1283bc2ef12fa01fc03e8059123241dc46488f902be240496c507785de25f45508a5314122ab483b886f0dae3e3a83bc6d51f1f471c56446dd8dce1b7247dc5fd01c61f9403f807d00b22464688839105de0cec02b830b26d634e406c856502be25f446588fb1201338622785bb0af927b619c839105de310c1068179053e27b467090db14e22a043a08bf914d93a864008a78882f105c83b4e7185be216c0f48e71081911a621d8f8f08d1231e8228ea11fb9223e24388c714f6223a6c4d437003d191e1808e548a5314a432386949a2b16a46c48ce30afa298c029809700f611bc68a519597d22dac8ca8beca37b330c49e4dc9900e37228cac7230e7a2f6c8e38b1c9c77383c71d518d8da2454617a8930a0eb09341384fdf8ff246f2791cf2310222fba7b3d13526220cba7a9c5b30c213a9e5868b2900562d0a6e4d37d16a5307e156819b00f529061f7848f10f90fbe7f483ee93533cc48ca8d5f1c3d0fbe247835b1c121fc42e689a907de136c6e48cde93530d6c3f885cd1482123c4d489fd12ce239c60f87ab1c2e51fa6afcdb71ad227f44b385691d4d307e1ad87f10b9a3824a4d87110e26116470e9359100a034c6b48f311b6e162c2b48b8293530d6c3f88e0913521e043888497093248024d4d3f513512906247949b025126a640e801e891f123c5208d5e891f357c83a89a922a241b40298d5f003e307c7ef8f531fd23b042478f311ece207260fc9a922a241b40298d5f003e463460f8f52a31b26a46af918d10b236dc8a8906d003e307c8f64f6793fa259c7b387631bca2efa8f6cf31266e27f44b38f671fce1d8caab8b8f1b3e2e828c6cc6d1abd41d64049075016145466af915114831bd411586f31a9a11342219167148201ea8a8d1511abd41d602692bd20e9454640391510161357e00f8d5f231a26a49ab4f53976a2f9c5d28be1002e27f44b388e7277e4b8c7758db7085a11647a9518d900e17a40584d5f9352357a8abcbaf0bfa2e32865c53f1c4311342544d5f99ce563c65e49879bbe10b434a941d213d104e5008e2d13fa239c4b38ddf19d2104c0d88c25130e37ea4d4c7fd1abe02c44d4804c9abf1bd47638df10446519c1db8a41abc201ba00fcfc524aa1fe400f8a411f8a495437a820d084e2fdc58e8bef26f6357c59c906d15fe0ce401993029abf3f1492a8805084e290400f8bf7172a1bcc221844d0dea08ac03d82232bc22fbc9bd842d04d2159c4b389ef23d9007e213801f258609949b244a588b21292643c84d1c45007e5e8801f2936317c930401f803e109caa68c8719cd007e00f8b6a9a2b13c4250401f948234542da801f17de455c9314d1597a2290468a87f3239934565d38427178a0d6c5e88a4107de136c66f81031a2a2edc68d88e713fa357c6e4ce1d2a75357e5e285c12ab6007c5f4877323193456520818f2ab6201492a43ef86b60f5c1f7908128310fbe1ad83311f3e387410285c11b920fbc68a4a41884e2c747108a4121962ce45b594171abd506609093e8a82f0d6c3f885d12a2a565a865d0cb1f8a4952865c2f9084e432aa07c2e900f24afa520ce21084e3ee45b5926510ae2902932cb95174e2e045e28be924aa31bc5f7937b24ca2adc4c88df527eb201479853ef84ca2fbc3df8b95174e2b745278a9917b6063c5db899f2c5625c29b2cbef03da432e4039288990f321c92a4e2194f6) (ReplayFast.packedGroup 6 0x25f410b8049018e29ca56fca2d005e330c3b98391102213a43bb876311f6246468882ef127a3e3444b88c511ea238c02482d506160cec10b800d14e707dc97b42d5998624f41c8881112320bbc2b280d912fa057c0d782d4945b330c1c88043102213a43bb876311f6246468882ef05f23994187833706760cf40168189051e21e444b8893119622bc47e8ef30aca03644be82d50786240454c8ea31e362f6a480c3c5078e2404a7b42d5a6d634e416a89009413330c1c88a8700861efc40884e90eee1d8c47d89191a220bbc2ed8e330c0655cc5ca8a2714e221e444b8893115e23f401587071cca0c3c19e8ef28e0f330c1c888110c0613a447d891905de428c383429b85364daa289cbb11c662e3a024c39105de0e0496c82b70535010e6618043009220042898391102220345b283bf0ee62d7c5fb89bb8e762d52383cf9712f9144e021880d150e1ffc93843db8be2235cab94049950e010c0248be50ec6012454387ff17bd0b6e39d8b78809334441c882ef198629ac021804905b60c2c0698c430e0e200447d89190ffe2f745d78a8914e620443bb84e91dda455c4498ce121462de44be87411f2d0b6e42382f9066e0cec19e828f1022144cae783db05b610340f48e5c8a270cf442388010ffe17c48ab915f15ed012653588470086203417c836d0ec626ec19b833b067a2c5c57c83d903d2542497e8409241a0b8489583c12b9e0124b0c819f0a261b124ddc0430ec6290c546880117623444621806591f6330c1c888110c062824a80404394d6200447d8d1119860e4417787bf102213a460590e90ee2010c032870718860c2c776950100d626ec5168adf195629e47198a7099570bbc5048b850aca0364844897c95bf1dc4274800915be28242b28b84945b29ac60590e9008627b4032c84305f20cdc19d828f05ce21fc3e987a700920f7403249ed9986158c3b883910ed220442f884e90d1a23ec68882ef0e0e310c1858eed1316034ca8090050af623842df8a09001229644f68216941313a447d891907220bbc65590a312f9010e6618c0b21d21d240f68391102229ac4008a871a220bbcab9915d066e210c1ec832d145a20046888bd71412010c2d38611233928b63cf8a2c9817302c6618391102213a440088fb05de287c5348b5b12fa32ac3ff8b6299571b6c3b8909a9817330c1c888110be229ac42188011232203417783bf16b6155c2ef8b59070219bc2d38cab0786547c36190f30a7a06ec9dd4a09a05a2eca354ca91148e302a351c3e507ce49648d0832b23c9010e42180432b9e4b2435186a90d6215ec50484c88087210c41a804310fe14f417283f5217a1b12874d0e918a545b61de8f56a1d329ac5438d1107221bd41068e650ffe210c5ef90e9067a07a457b50e985f22f7c19d833d051e2bdc1ec8cd6a05b2e8c5eb855713953b7e1a683d9277a20d43d29354997f272c5eb4abf85ce2a6e1a5827894d740b44008a871a22330c1c8880d102229ac7978edf15362ea465f87631762457440082f906760cf4147863715de0b9c1ec8ec31e1e4ec43d38abe997f20048748a9b90022a1c661839110223cbc8168a6b101a0bbc17c8285197e0cdc19d833d051e2d7457891e107b23f745dd953d0aae272c54d509b923240143a9909aa147177c7ad81f725b13b7e661839121460a1476f8bbf108a2d7276fc39119863b7c40850a39002428c4228bb122771d8c874c7ff175d428e6618ba9072220444068636a1373e141c2502d8dbe314a4dcc9b912f92a1e0ea8a8718a53f163bd877717953e5e15091b10db93c8e40081d5950e07545e88fc524bd2a1e0ea880d150e200400f88052b864a8a724c4511d01364ea3d95fa950f364c0ea8cc3072220345438bb71e4638cc2de8b94950f330c1c8883f150e39244084a87907e330c1c88a8704762efc1428bb0950f20fc6c98cc3150e20f4a2c9048950f2efc5438bb09dbf2004724c76315371ffc54d4d939a221fc419b915c94a70d943f841d594a6364c0ea85bd22920602529cd932b8a07560ea8a53180b08ec5ae4a5394a63ed40ea8a5319860e4440885f11b2634441778e65061e034c7248337196e33e417c857f0af611442e28edf2a162d645aa94870c9e2d842308c049dbf215c74082e700c139260ea839119860a14533880504762d8a533c23b16b5294e0ea8a5304762d7a529ccc303da1d241c8881109d23bd414281d51b2623ec3bd8e4d145e2d6c44b887910ae23f44578a67041a08545298b0c94cf158c48c8d1107220bbc732830f1de60ce476f41d599860e440ea86df0ee629cc5df82852c090b56044815e83ab330c406839110220b545ae8b6503aa18da16accc30722203440c881109d2364c2b188fb1a220bbc16a8a67177628cc5dc8bbf17ee1ddc0308b732bee1bd45cc820d061e0624aae898a94cf0b545338d93103220345fb839106da330c14282f9069e39245d88bd5261257dc9168ba1245620146028bdc9c930e4466182851b261d8c7248f7da1d22eb2724cbf72b5220143928b7894cf330c1c882851c910b5666183911b26299c14282d51c934f8c5d542d586da0be416a948726110b566c983911a22330c37a820d1cca0cdc65b82ef061e00b45fb88110c1a0a14274856311f624643b18777213621e447a88af1de60ce416a948716290b5637984491b32)) (q (ReplayFast.packedGroup 6 0x25f4150889711fa1a3448c8d11061615944c582d50bbe002453889ed050d02ee0088cc305420e4440884e9005e012447d89191a220bbc9dc8c27067634e41858eed0a5a0a742b280ba85ab004466182a107222044274802f11f61c1c641427d8a7a027c42d868d002208345438cc307220db416a88110be23c3c3e882e705ca1e6c28f85190a3a07b49d9827d0df601ec223844d18aa0c3c2f78aa7019e1692187c01119860a841c8881109d200bc47d8d11101a0bbc8bb8f2d067a1ecc60b8c271dde1e244c542d58a7a216c5438d1107220bbc57d82d5172205e418742d5950e0b54008430f9d122c6216ac53d10b608340c48b19042a2f344b2827d8a7a216c78786fb05ca114485e93b300f5062629e912e81cb14f44b240bf829205342e48a7a8177177c4c540af85ce385c20681e11382283402a9434802334441778391061e00b4732804911f62464661881109d2062400886df017e039443c852d119622bc057833d12fa1d4c1bf8385035e02ec191815e815f0bbc54380bf11f601246618391102213a4688830f005a004436f818901ca14b465f86fd04fa399419b8b6705aa2bec06f833917222c640578bf7217d0b560918043150e2fb46618391102213a468882ef061e00b40c488fb01ca3064488804900221b7c29680bf1cca0d0414eca8712320bbc4be80570ea64daa072cd1105de0e441878cc3102206247328043150e246414e8def070a06bc05d80e50bfa42ac0af88c912260b542898bec85ab34441778391061e330c408818912320a741c280bb1bde06bc07285fd02be0dbc85585630ee202fc13e8e65008623ec40682f906760a3c16a8af7100a45da16ac5630786203416a91f116d60efc5b18a6926c255dc4e18b59215e2d8216ac6070ac60f0c4068bc5177a29f4abb89c325ca439485792e881cb34441778391061e2464661829d070a02ec0aa8def035e0f0c3b880111022062413e80d31cca203417c82d506760cf414780e5115223140af85db050a15845758b5723e236da330c85b2a1115861b686f50de6087422480d126da01145788af715ce1e7442d82c085ab34441778391061e2464661829d070a02ec6f78811031239940218a8717da2e4416a80e511562444289c05706810b5613e8011150e1dc45ef8bf705de24646f7804317da2d9c1e28d1107220c3c14e8385017605540d780bf01a6399419b88fb02460ce402a8b19157e55dc10e86f3286a2f5c224897d0dae1b5435480d109ee07ee022801a817f004468882ef07220c3c6618811031209f4732804900862a1c47d89190aca02fc0fd8771053a37bc1c281af0bbe057c46488ad01ca0cf476b8bde83f702fc2b286df031217c427480d3005a0cdc43c852d115e1d240728123067a0ce45c88b6716320b9c2bf857b089211442278055238e50d413c91d9044e087442d807b1e5e175c0b480d5823a0342008cd1105de0e441878cc3102206242f884e904fa034c0168e6500862a1c47d891903da1d2406a8565017e0b54072833d024e0ce45488bed179a2e4458c877b2aee225c5eb88fd07b60e0496c82871f5e00440fd87930a26176c79788d72b11144e3c98da70fba262c2b08d3d08ca27f44d1870c87b7177c76b42d599860e4440884e9008623ec48c82ef115222bc46288790ef60a746f78bd1070a0f1c2ef815e81ab34441778391061e330c408818909d200b47328a8711f625f416a833d01aa2a444db8bcc85ab0bbc4be8cc303da1d246888391061e20440c484e904fa00b4732804900862a1c47d891905f20b545e68a8117a214b419d829d1bde0a3cabb8385178e02ec36b86d510e621dc46588af11fa2404191ce3301c90b56661839110220624274802d11f62464177877b0a4e21e444b88cb115e23f477982870bfa0b5213ecd1105de0e44187802d1cca012454388fb1232330c5f28a8d10220cf4274818904fa07b45e58fc50e9221e444b8da7115e23f4779856501b226e213ec049072234447328a8717ca0cf457c8b6505de0c3c6618043101a20440c485f106da0be49fb80d3005a0cdc1ed931b03d2458c5d0827d06463c1a13ec39119862a1c02180490a260db417c93f70de62f945f492a104fa46aca55810317aa2a7c12688052b0909f66618391008620442f884e900922a345f488fb12320bbc32186610bde0554402838125b209f45ee43db8af6170c63f404980862a1c47d89191a22330c1c882ef10221d8c3bb84e90ee623d42b188f90bb6180c0248e65061e00b40698c1910f2225c45788fd1de60cf40938a9117da2f347978bf707b62df45d18557034a270c832404991f224646618391150e010c3df87630eee204427488fb0c0600bc44b88fd0092177c47182ef05f20db44be86dd04b21cf494e48f991ea158c661839100862044274877711f6344417c8a09145a00bc47c8259067601347768a738d1a262a47cca09145a330c3b9839110221ddc3b1891911f128264068a870f7e4c5c5d948f5998623ec5438adf148e010c3df8b911f1a23d4462893d17da28241c8881112323444177802b14e60c3c2b280d905aa25f4480838095bf282466180430f7e1dcc3bb83910ec6204448c8a2d15be2e5401588f994e605fc96c804903ee359447c4a73805e330c3b98391102213a43bb876311f624641778879112e3e5c46588e311fa) (q (ReplayFast.packedGroup 6 0x9f216ac05b0102017403f805900fa1bd439b943c853f08c402d808100ba01fc02c807d147e1da413e423595822b7497593930c9e47d455c4231955a08c414f8ad5266608d214fcaad04621cdc3a08ac515623aa414ec6f30dea37c48b3807b0886088caf08fac846b1fe456c82312a9a2b4456082590e661cfc5628ab12842014c2a58ab917ee2ad43038dab272508c63fc8ad9010201fc03e805d00b2016c11a8ad104621dcca1e423184621bd211ac231046a09f637a8ac4846b2a943fc8ad9182608dc11a88ed11f60a7a11ac2150156029c130833b06721ce45568ad5153a1fcc558423184b2020403f807d00ba016402d89dd053a50f41188235040a01e413e8ad10f324afc38b429f900e2aa214dc29b0de50a76552825913ba1bcc14d8ad10e7a2b5412c87ff100e007c0c08aa885371e64402875f09da133481c4287823e46da13ec7730ff22b62134ca79152629d20fbc4fd0d3105fe0f086bb0f3a4972063c2e100f502be03d90bd1a01007e213801e8113212c3f640658de61bd4228821d044e524403d401fa69e007cae1801f06a6022400f92551d2601942e085c5015e01549e140af803e0d9467a8bef1b122fa481580af0112019400f85c10b561bcc37a844904c63662057c08900ca007c1b285c10b8a39ea044c01f011250dc0328bdb0b822e043928be88113007cae19095280d01965b5806517a208ec8e64065803e3b145f7806504822ce2032c80d26f62e5403282f906a6022448b8c3315fe063c06f82690ad22dac4b3823b13de372492a408986a63ea45c08bc50ba2048c04488612a364fba044c23b24c9019640685c10b6a17345ca937b174e2bfc4418b6b16a608ec40392868087010c0328d11150e2fb40448b1d27722f447da80108113010c032808902fe2daa044c0c704b2010c0328011005e23ec48c8cc307220bbc5e2828510220a8427488791f2e232c4be80af011200340fb92f482ff010c032804917d2216c173817f15fe4a6c8f8417f80860044032804917d208344e082e70246015454d40c7808601240328be9150e2fb448c8d1119860e44177881120f605fc7768bc507020cf45b583c323e22bfa032ccc300ca096413e893d018d01960328cc30722015c4088d1105f23d0c79b806101760c8a13ec06519860e4402b88110022246468882ef04b2031c306817f1dda180c1c092d9066e0cf45ad83c303ee2b9c5ab8a6916ba16fc7ee8b5904fa0a7c5af40c79986015c1c8881109d20044150802f11f6246417788791f2e232c4be80af078e29a416a8089001a4dba057ccc307222044008891926d634e40fb85df011101965438b6700af2a1c024802b152202bc008802f11f62464661839110220a8427480c700ae4dac0fb828704b208542968753002200bc6618391102213a415088fb1b4e010c17782f900ca25f4026902914e50a1e6618391102213a400882a1005e23ec4498a8715220bbc7cb8707011225f202bc011005e330c1c8881109d20a8447d80af0056031c43c8915115e2a1c0918d1105de015c7cb8341061625f42b293a2818f2a1c0248be5123234441c8880d05de0be41b681770c1a05fc7768bc107020cdc42d81e90786528a015c0af0022083448c8d1119860e4417782f9102200ac063860d02fe3bb405d8381051e0f0c173866115960c3ca6a40c799860e4440884e900220a8401788fb12320bbc43c8893112e232c47088fd053a018412c8f9712fa0dbc16a8089001a07dc1bf8385078e057a044c01119860a841c8881109d223ec017889711fa224c47088791196246417782170ed20a1c063815f011206bc14d436f800e020c0048a7d042e0a143b49504853b00440178cc30722204427482a111f621e44658da7005602bc48c82ef05f21a3442d81e901763e5c14e897d051e335c1e1936b1a7207dc06385df1316057c0419028853f41dc8a9427d854200bc48c87690dce0a1c4be88fd0ab6156443b402b809200ac54682d51762004485d820d0dea2f2a057c011005e012454388fb12323444661839105de02bc5f28a8d15f200ac40882d5067a1ecc777829f054213a443c889313160dbc46588e1182e1da410b89d703ee316c1c28ccd02bd02be6618391015e09f40308259077e0f6c1428a7d05a90f6e6618391101a20446db856300c209642748011054200bc47d89191a220bbc5778ba9067a3bbc14f8c1710f2224c1b789d7119623843b48512877f02bc13e806119860e444088011041a31d42ed8e4d0dbe1bec21683db077e2fe402a8abe877f018412c8cc3072220442748011054200bc47d89191a220bbc5c38aeb077e3bd419e829f182e540443c89d711c2232c289cc5b042e33349b743db8c0e32ec57843bf9a220e44575833d053e0dbe6618391102213a400882a1005e012447d89191a220bbc19e8eef10f2225c4c5852d119623f460b8211050e275c0af8c5b199909f66618a87101a02bc1c8881109d20044150802f041a010c47d891905de2f046dc8ef51722225c47e827d16323e5c173897d069609e402a8bf9179a48dc108876907b60a1a187c34b20e909f617c8259009902be0088a87061e2374543830f04fa2c6442d834b015d0c3e13e868d1a22330c1c8881101760c3c191ceed05390c3e42d82f9066e02bc147429d85de23ec008802f19860e4440884e91f2e) (ReplayFast.packedGroup 6 0x2b642fe807d00fe016c040805900ba2abc0028aa1015202b46ed8ded13262ac44b388e70b9a01440398ad7213d07c654e852b156a144c56c802b15aa0f240c78abd0bfa0014550836900fa01fc02d808100b201745578427157202a4056883f158213346ed8ded13262ac455188e70b9a31cc420883d03e114ae0158ad5000a395c550451380562b54556884d0a5507c685881f0884f2ab40028aa100562b541b28427286e2b42213c02b15aa01f403f805b0102016402e83c9155e38243928ab087b7436ca1e43c9800a2a84015948715a90efe5fd820086df16a4a8b42d58c521d0a09ac2e702690ace0218c8c826b0d8c563402b955a04d455c82d51582133401582b285ab001455083bf05aa0f6c4e08ad085ab0014550834b156201543948ac9049a3274213418983d20d2c2e4957900a23c1ca288113219601ec0cd819d23ee006c29c8f2b12f104d60028aa1069604d4552802b014e02a40c48ad907921f9c55489e11a5e3aac68382d483130624560802b06de1f9a1e4c02b11f632320c4c07d00fe016c040805900ba0f240028aa1069630cc5578189000a2a84715832f065a047408f82491af2006c23c859d0b5e1ca45584189800a2a8470b872303122b421e4c05b00ba01f403f808100b250f40028aa10e3a0f6c39a8ac915a22ac41268e1521ea385a1b7c9e11c5a02a405683c90d3904d60028aa1026a0dbc55644cd8c8a193c0714135953a0014550802b014e02a409a8ac527a2034c6854135953a00ac05380a9099a040c6898134899b0014550808100fe01f402e805900b6243438e8aae805700ac556409984520c3a015c427099a0264552833d153a00ac56c8851000a2a8417383370a262ac402894bd1b061fe43ed91d90a822feca7a451390a2001455082e7090e1cd45628e9109db360474043c98fee2b74324911280570264552833d153a1334560833709da2b74015864f0a962ae455a8eab0c0e2aa41c88512805713345608099154a0cf454e84ed15ba02a4056869d067a2a7419b80051542020403f807d00ba016402d89931322263c473802b18b62aa4410881d142a3aac1e48aaf157224ac45c87052201152e321864f1e51144e05480ad22162042276c00515420b9c05480ad1032211476f94f501c6190c1c585f72066204204cc00515420b9c19b84ed0a262b2412680991b0643d402a4513800a2a8419b84cd09da144c56c8ac1010201fc03e805d00b2016c2a585f7157a0904a1e87691a31152e2668ac1066e001455093931322330c38e8811158a0e2c472451385ce3e6c1d78851191e103c1eb91c089db0014550836f808e2ac40028aa10e6a0dba266c4cd153a0cf45528aad084e0014550808100fe01f402e805900b60b9c42d84ed09fa2abc38e8ac50452361c92244fd8f420262276c00515420b9c80a8ab100aa1ca46c28ac883df211c1ec81ef2c31133655683bf877e109e56883db800a2a843918f8e877f2ab40028d0f15410dbe1208ac4861f0ebc9214235868619cc1878ede800b08d456a807d00fe016c040805900ba00143958aae861f573c0f4920a85ab040ca62427d8ff21f02130cbf7091d08d611a8ad100fa01fc02d808100b201740028727155d08d611d8aac846315446d140ab888215e2002c05b00ba01f403f808100b20014a1e80ab0e6e2b52055c23100b6017403e807f01020164002943d00b6020402e807f00b201f451f876915b209943b08ad0800b001455880ab0e7e2b42055c2d515aa099408d8ad9154a08d4055830f155902ae16a8ad5046a09f4106836f000a0f6c0554235866e1fb442b8aac81570dbc08d8aa504ca2b6455880ab014e02a413082372b820efc11a85ab0b72264c55a8a9d117e453a1edc26515b223cc7168235077f378c556436f84ca2b6405580a7015202b440c883f0f3e0abc0718ac10e260cdc2fb823707b61a7a16ad0df000b2fdc16a827d077e0dbc38a87110f0255c43d182050f3e2b742138ab9046e1e8456a8ea9000904ae67980bba7aa08b2002c4cd0d1a2ad410680050cb22af43fd8ad910122aa405d881f0786309c5568e9b154902ee4fe89fb19f602ec0958aa5153a08ac9018aac800b02ac053881d13fa00144738cfb04c2415c7d5833702062a949b98aac899b2b043278d1f25d5109e05480ad023e327cab6903b189a560c55e8ac1156a190c2f9917486df508c1328bf70e222b0456c8ab506de3d8455c43bf84b20efc56a8bf7091e522c55643db9c3609821dfc73d15a10b5612c847705aa2b445fb9169156a2ae405480ad091e2064400883f01c62b042f986450d2e264c4b38ff5240d0b5623b8ab908e209f412c82d515aa508c132811b15822b645fb8ab506de1c4c379820513365304116436f8c0e153c3c0879f1fca2b7216acbf7156a11dc55c854f04fa3aa42388459041a02ac05382d5154a08ac111807b2bc20efc3f389df13ae337444082610b2208dc081836e877f0cdc18e83ad15590dbe2388713249655c216ac4771572153c22c827d041a02ac053833b1f56277c4eb8cdd18b622041308591046e040c3898da10f02162456e429f82da03ea13ec27d05aa2b5213ec05b0102017403f805900fa08c451f829f15b2099413e4323906e123a187c0a701523db4ae28a9d156a037c09b88bd18ea23ec6f38aa910122af213ecad10ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a540428a9910020abc53c855706d216344b88a6906b6200c5308a8714c90216002800914ea002c0038a8d2b8a29f41328a95010e021401e8a050082193c2c9904712e2239c4c989fd1ebe372c09b8a811c9e1dec60c89bf0ed21e5a09bc0051986099454a8007150a02140418a050236298454380b1124a09a4408400b8016296409b8a8103d629f439c873114ba4b5454641eb94e204dc5408437001229d42a7803d00821cc45468265152a01cc4b188810b1a423c1b4817c826f002c52c8a6906ce31747b68a8d14fa14bc09b417d9d422a6209bca71001229d467a8cb3152a2a6430388868017121c004812300160cdc3f887ed02fa1742005c48714d2048c538800914ea002c530835b2666004e2e887f08017153c01d803d01be04cc45d888122650026534800b19a229740058ca714da002439c8a80801707ac009813700130f4c0038a850016298408d8cb7001229e43f885b1100a02d4808400b800e2a1465b800914f2202453287f10b6229f448b8a5914e2037c177962514ba1fec19c8a950c0e4f6a004c007150a1fc42d88a7d122e296465b8a711c1229b401d803d001225a44b689491186002c53080df02660ce4b128a5c8017001c542803b0082046c546873f0a5e29748fc8492801317cc2a88007150a23342b38a61085a046c6248a8d0e7e2972003c00714ea002c0048ca714da1cb47d48a5c87a70d3c53443c9869a0f647ee400b80162a42160c67d26c5015e336912c8017015c0038a750016045c2db83c9096e1cac52e8c0103be0b0400d43c98016001c53a85b717fe11cc3958a5d06a2439470b8cda85831c8c3958a8d297a29720f8c5450fa1002e005872b14b9002e52c800b14c20cf401d803d0e3a305c54089e11a0e04cc06f8a7117ee015e3948a6c80170904213400994d2002c530800915221ca4395871d14da2974540803f84520d5c4728ecd22cd002e0048a91007e2a64391800b151900fe0048a91000e29d4534803f067a0cec52c8a5d0e462a34394816f14d900fe534803f00820f245468851152a07c44ec89df00ae26941608a64879300241e441f1a2320026009800915021dcc0f840098012297453488570e4e2a32160cd03100e2a22134c5f7101229e20f8ca9503d72134534417d90b229a2009ca8d10ae29a2004c00714ea0bb454a817d15321bf4a198a71031e29e42fe8a69192a215c1b28a7d151a38243248fd714d9001e0038a990012004c0bec84114d1004e0f88a790aae00f4020800906d216544b88c75000e2a6441f8a7d1f522974393872d151a29b4a2a914714b229c44668a610d5629a2004c00715322a443918a8d0012002e4228a688013002454a871d15021cac52e872914da1c8c5468007153207c453c800b17ee29c2005c5831e4e17f44b88c751bbe10b437d822914c2367c0218a6914b2299476182e707a604d43d293b11585002600387f71531001e0f88a790aae00fc01e80410cb216544b8897518ea330c4d28d031512001c54887290e561c745368a5d150209045fb8a6114e200243fc8a948013155c01e80410bfa1bbc6f383031021001e020803f03e229e42ab803d0cb216544ba89a51a06239c4fe897112f6330c043800b0012001c50281eb14fa387c5468265152a17dc2f185e504d220443bd877902fa004a134c1f114f2155c01e80410cb2165447389fd12ea26940f58a7d1c3e2a341328a95007e340c4b8897b198628141ed41eb808207c453c8557007a19642ca88e713fa160c1348041007e07c453c8557007a19642ca8975134a340c54485830dfa1e043c38a8d10aa0b04540871f0e4229b452e85c70a8a4b546b187f503d61f62160c8550de61bd440382c087b700142fb88110bc6179415184dd02fa14b21b4c6590c8a007c41f8a7c83e307c41b48a9107b62a343948a6d0e562974266c9c114d1109e38e8a8087b70da41e4c72315210da637e818f03e216f430b8369151a1c6c3928a8121ba29b21b4d5c5031d07c64008a99007e01040f88975134a340c4028a8883e3200454c8a7d0c9e00f40208592826f2a54071c773150102b620a8935129e12e43b4843a815300142c588c112e217ec63a8d1113e9029e7468b2a81031bcc5f8407f976209945d9407daad62e92038ce39072227bc48390aa80bb37d4875405b800a3bac4b88c75198638cc3ba8c97216501665ae9437177d00ae3078f50800b016c02c805d00fa01fc040802b15aa0f242898ad900e22af40c78005014e2ac4888852b07b5029e0388abd00562b541e4818f000a4fac216954f01a616f40f88427157201f403f805b0102016402e8aaf014e02a405684610926252c4618c6b026d00160158ad5079201c40718427157201f403f805b0102016402e8aaf000a2a8456084cd25d6263c62d8dcb0f021e1c56895f9155901c60f8851315b2109c55c807d00fe016c040805900ba0f24557802b15aa001455080a9015a176c1b48ac1099a17dc34d8993132237b44b38cc31562453455a8811119a371c1c5807115490da603e807f00b6020402c805d07922abc2138ab900562b540028aa1107e2b741b485c7156255742828ad08a5700ac56a80050a0a2a821b4c02b15aa00148a48aa083e300ac56a800515422a741b481f12bb62b020f8c427157200ac56a83c9153a14ac0c78abd03e22b7432c8ab50a26) (ReplayFast.packedGroup 6 0x1fdc5f6868d1a8e1b6436d8db113f625ec44f818316f9227e3b08bcd18ea2ecc3468bf70de62e4471e90ac8abf3fe443c418397662f04297876317d61d9c3b28a470ffa1fdc5a78bed0ea6226c259889f0bf23fe43f0855f1b6245d42ef89fb030619cc886489f8a2619842ca882505ee27ec48c8386913717ac2f387070bf2152a44bd3af0b3d11ae111846a912b38b44c3404193260102449c5950a2522465e58265179d1aa62b8851281532c9c5948da51645001e00380a8800b0014354452d800a14b2443c0051ef5104e003841290f7001c002962a820f001c002810690f30014003911e80bf001c002805e90ef0014b0440bd800e001405e4213800a001c1094873800e00144fb417b800e00140bd4689800e0014344486f800e00144a9486b800a3e32434c0052a011fd600294de8fe7001c7b947e3800e47f23e1c005000e41f23c4c005000e36d23a9c007000a3e12398c007000a1f8a284c005000e142221cc00508711c5e00290fe8e2b001c0028d908e0f001c7ad4525800e1492373c0051ea91b76003800515751aae00390288d2f001c848467d800e00148374673800e00144e14661800a001c7d74603800e2aca27fc00709fd177e003886a8b73001c4374595800e21a22c4c007000a30222bac007000a227a2b8c005000e226a2b0c007000a21ea2adc007000a2252047c007000a023a2acc00510f101ae002806a8a9700144494539800a3062289c0051b4d14160038dfa89f70014003889089bb001c0028d8e899b15d437944c996ba41845ac44938f0236ca200c1c11c5e19421edc46111810e6e28f868a86ef524c7c48b1086d31724a5942398662566c196420fa17a235a071cf9525cd00662db8018810b21142644083a2d601ea032c0e9063901060038cd91c9e275201ecb0b0e7a2e8201dd069161100662a28ff31ce200463368671003500260f4839a800f00640048a9114d2001c542801114b20cfc8e38a5c802300ec042801101062a54534803d00824e9c2e180f72562119c53a838b055a459c7de844b14f216042ab86290b2229f47dd89708077006419b8a6900122a440038a8514c20cec52e824d2385006601d801109ba2a0453a8083152a29a40048a91000e2a1400c8773187e2a3201dc0e314fa00ec03289d681c700440428bf701c6141452e40e381062a541078a8d01c61374008420f899a004201dc00922310046536800915221cec5468a6d002200ea0edc66d2c2d00ee1ed8a80802329b40038a850076010437a86f3085a08e453e81db2ae20ddc00885231fd6124c6ab894314ea019644080648023021437984490dea226453480110fa21f5429c82e7080201ec850822c83b729b411c820f010a1bcc22486f51132027c7f5801114d202141bb84fb14ba089c03d81db0a2500460038a85010a1bd4106889901062a5453480091522459c89083ff14c229943cf8011009a276460b83688473001c542820f010a1bcc22486f5041a22645368083152a29a40048a911eae078411c807b06ee03bc289917d22ce448452c8a6114ca305c00889d886ef08741bb451381de05840d0423994d2078404f885b1c2e4f52107c0850de615dc2b8820f0be21bd41068a6d01062a540048a91047229940198a6104821d0452e4239810a1bcc2bb8571041e1bd444c8a6d14d2200c8908a990a26216c29c8a7d21de08e453c420f94d202140048a91066e083c530833b067a29741b4c36914b108e632480091522001c54284fb19fe08e452e83c30f1629d229cc22706ed144e2f88007150a021437a820d1132020c54a8a690a263d5c85e81e105ca37c4207957d14c20cdc0198a648a27021444c8a6d14d23a04173837789f62972041ca69010a0ddc2898bf701062a34428889917f614ae740881705ca31e2041c377010a2fdc0418a6c8a2729a404288530c56205c1bb808514d222645fd45059502002439b8a9086ef2a040048a9106ee1cdc52e42398aae00245488239226513ee0048741152113765fb8084896f55dc27d4437869630ca213c2e7293d0f6e0048735152102160428a5d06ef001c54291c714d10da60038a8502fb0934695837723be55c2042ca6900122a443a08a6d0e6e2a040be8a7106d2296404287e687a70b9461740859d5200ec01e89e11a0e04cc04280d3255229821b4c007150a0024548874114da1cf454682699d0e07aeab8918682fb0024548833f067629645308a69026f3aa4043cdf12405021601d803d04f5020e004873b1521002e4238235055500260058a7d01062204004806514e9002e0058a6d0b8e3f3a041c00b14da29a47f48a6912c6002c5368a7d01062004355884114f229844758a71119a29641b38eda810729f4534800b14da2a640418a6106b632bc67c808714e1020e53e8a69010a31bc0028a7112c6002453a854f288e2a64327898f13d2020c5028a950c0e01cc97d8a2910221a6426f900e810f002453a864f0082427c47389fd14d2263c42b884d151a2a5430387c31b9502160058a6d11d6556c2e08c8680cb00f402085931a36193c0be400b810e2a640048a75026e193c53e800b010a1cc439f8a8100ca297209bc00b026e29f42588a68826f01040048a75007a164c4ba8949010a00ec29784930e6210b43798a80810f021439f8a5d142229a2042c00914ea00f40208a8d04ca)) (q (ReplayFast.packedGroup 6 0x1b741e288788957258c4818fd288bf196417793a122e638c44b1845f2c1a198222ac84b19d510ce9968ae716aa0e2c064910716ad03260588b2105de287c41f801f10961544219890318b62204a6b86d90db61fb44e7833716b2032432c8d5d0bbe19cc413443382f23ea458243658b8e4554003cb690476001a119c103078633b2003c365153a001c2da8e2306ca001c2da87c716d1001e1198007153a2fbc1b288d902f720241dd8a411071001e5f388d9179e001c38d948717b101f64b888e718ea27f46ef8569086605ea003cb69153a2fbc03e8be706ca08cc5c988d914822cdc3568afd01be001c25589a9112a1152003c23306ca2a745208b3717261ab457e80df163623645e78a59174a4ae45f38bef00fa0ce4003845916d23e4c1198a9d17de01f41b288d9103a3fa46af489590b2357c40e473393fa225450046ad96d242e41b2c8d916fe2f3c356948711b2506c5bf4233954608ca123cca90ae228c2119cb691bfa08cc2588b6884672acc7dc88d90e662c6c55a8cd106ca33e402a824706ca57d41194ab5953a501a399cbe711b21ccc5e74ab397ce236484e8bce9563146c1988aaf83960292556c16701a1236646c8b6895533bac76a8a9291b323645bf8aa917b208eca438b1b0e7e2f9a554c8d90476491a552d48703012a8e11d8b6891b32a7446c85b504c22da246cca9d11b22da4550c34f0476471c67c848e91b32a745f78ba520da2bf45b4834f04763fa467c84ab178648c40c78b93103a23644fe8a011cc638b46a842619bc6294c13048d98be223646db4a9da9162da254dc20504ad2a66a45883d107e1e7c6588e352a822a5623d94ae892312442044a918ec23702546c07b22ce067418e4a8999a2013253cc4c9047629e2542c92b177d2a0606c80e111251436286875e94fb42049734a7994f22efc3b18a7d177929e6495876314f22e7c53ec8050ffe3cc253cc64f0c8a007c40081d494eb20247984a738ec6550a538cbbf14db1d8c3ff8bbc87bb0f749d8475988a21d62533c0f514cd29a62a084a894cf0d8c90e4a6586a24db41984a3f88ea14ec2534a0980a20d440c5801b0492282403d844b095213c42bc4533822630020c5c05106a214cc03d89eb08822824122936d0315282613a82a904ed14ce2258533095107565048a5880ff1a3421e807f016201340ea8bab147e2ec4aa68bad087a1c84586407f8fca28fc03f81d5100e4bc251fc1d5175628fc8464a5994ca2d6c1a78c5d14b12996532834919ea2d6a532c265003e10f4502489592ce239c44a4a61803e215c69783ef107129665d881d52b7528fe0ea8a3f175510f60ea8bab0fca10f45da807f147f1d847b5443d887a50dc5ad443daa4a07567b48b5b10ae07545d8884d147e2ed20eacf6916b629640ea843d14bb0d6c704941100aa510221ecf6916b629641ad81d51c122dc442b843d176107567b48b5b03aa210442b8a5d04820fba52ecf6916b6210442c8f31172e21340ea8db7170a2ea442b8bb1176a2dc46d58df494b302c47b48b5b109a21640ea8db7170a2ea45da8841003e2ca471c8acd13de27a44b889fb12ce29645cb8f311ad2367c8478cd919fa070461287f494b32974b128a5894bb3da45ad8841003e215c7534a599ed22d6c4268bb5016221640ea8db7165238e44f789071082007c56689fb05de0e445c2885717622eb43c386f503022074106941121564f320eacb5b03aa135ea88959683ab3da45ad885910ae21045fb84d70b5656a47988b2914b2075450a80b083ab3da45ad8841003e21345da81d513f6462a52ccf6916b6213442b884114ba2ed226bcf6916b6213442b8841176a007c52987f106b6296222bc6f308922fdc08d86f513ba0a6c405845713ee094c26b88bf224a018a22bc11b0dea277411682ad055229841f0845694c3311c45f8e9884fb099413e4a5d803e29665d88ea7147f1d8c4038bae945b20647414a0d8b2a227a504c7ff175e299c3fb8bb10ec62ed2502c7fd1d4d0efe5fb83be93ef3efc37a49f59892114404d49ed8cc2209a4f3c07708a2380c820857e93ab25ec4b849c797f63222295cd291ca20c1c3d09550877f214444c8bfb077e14aa4e1c6e90fa126fe8408096937341fc0de81bb065d26de79295969317190c2f78f3080db0d24115806c930f072c70949798b7a4d224bac11d1f3d25a604b93ed2101243648684b892a706bc2f2494b81421e94a3e4949812e15ea4a1c0a1013a5222495cd3b1741249618c857e922f15fc228916692270a0c3a948f591ea2c12488c81718f20b94af948ff91fe1ccc4f348ff91fe2c5a486c94f0b1124069db8e812a5e151a47ec59f231e0a0247dce5706ca33e402a944119a123e65aa8b21160a1cb408d8b6091e723cc5b948f596aa1cfc5b248f38e5a2eea476c22717f1091e12395c691d70ca406846578cae1f52470cbc30bb62e94a8e92d10d0a1e7c76948dd9f224912464c3e5138d0ee61dc86f8917f355cab888bb9c6a006a45cc45109e922be098859e8b03170c2c048ab8f8222aa456c7811a564b1a455d49917bd22a6282882080532114014489f8ee21dbc28945e197822e8c911864510022eca0c1c8a90fee2fb43fe8b4f0d1a351c5d98a47123225ec4d6889f209a1d745be8767096a12cc0c1881d05ea28047168df50bf2178433083869153) (ReplayFast.packedGroup 6 0x29e4007880103aa154402d860716ca37d405e88cd15ce41b45aa4325a13e33a43da8dda8523378c0078803001e20f468e88010ac62034a2c8d332a16477202ed50b00b9097e01284828463003c3ff8231001e522c94740339f6a00ca118c00f100220f471f823b0fda406c19b880300bb158c40691dc801f003c11d805c816b2074403901c80bb003c2b1805d24de296202eca1f001e1efc02d801f0c0e1544324805d06da02d462d892f1042207466c8ccd0bc61794281815b06f21624498875708421c5436b85de816b016c303896313d22044989838b0169017602d801f0c921544303801312c627a4408838b00ba02f659080b58692502a02ec05b0c0e007c4f4856310220a8c4c789630c92154450f800f0f7e23349c08ef506aa41cc5aa8813017a1a644fd81ab110d004e62d892f1042004c40e401d8c92316c497882119b234f42f281af00bd004e66c85e30bca06bc281805e801f016c0078a790026017400e80b500b6003c53c801300ba158c0c78d69003e181c99b881d212e097c2b1818f13de27cc4b38e2d1bca37d43c38b7720da3f2200ec563031e35a40ea801f101a386488e801d03da121c1188cd904be27bc4f4896711ce33f46f288cd038256cc344425f9b724c0a118c563031e007c30389fd12ce37943b9841282f728047168df516de104c59140b58ac6003c02e818f1ad2016c3038d6680bb004c0078563101a017405a817b091e5704192832b0fda21846978f4482f702d400f801300ba203441c83cd1bc102d62b1800f00ba203405a88610fd61a442e8848f1bc102d64068563003e003c02e834f065a094c12a8c6d016a123c0bd8a6103aa040c118804508e21c443c08fcd15a508c63db81ec816b158c02d801f001e004c3038a7900ba0d3c19682530fe2174402680b122de3d9c9b6814108f645e4249871080bb20341a9824d0fda4714430401380ba5724007805b101a181c00989fd13f6259c6618811071601bc06985691b8e20149914013801e158c4068a4100ba0d2453c801f0026208440e83c30f02337c26d813d1ecd004e1a4801280bb20342b1805d14824ed202ec2410ac6063c0ea800f14f2016c303880d223a0074a0f944504be016c406911d0ac6063c6b481d514f2007c30392671b960f0c66f8103211e01f4957401d8c0e2034ade805d003a37dc845400f80b6007c40685630c0e0a4417c8349016a063c0ea8649001e313c70480b1048256f402e801d1a7a208411883c5078e3f5c34c90270ae2290caab8bcb03a61dec289400f831e003c65e40b58522016c00f880d0ac6521c8ed836708aa02d40ea800f08be347402e886113a651fa05ac563290e02d222ac563290e016c00f864914b202d640281ed016a117a148c05b0c0e203435686e713de27cc4b38e2d08b6476c1b3829108aa007a22dc6e713d2316c4f789670d5a016c00f8563031e07546f285510c92116c70f8fc888b7203480d845b10c11b9e356805b0ac6181c373800f08be07b44038a5b0161117e406845f14a11b9e404880525751ab602d801f0ac6181c1a98e090d5a20441519411290e063c0ea86490dce2ddc5bd8b2315d21e1c43a88cc8dcf016c00f8563031e075432485510c0e1f1c5218bd52aae37944b18c7512ce316c4c886e71a7a336481085708f8f37d44c989671fae3f22356d41113e638b44f78967003e158ca43818f08ab07546f290250c9223346fa8b2280bb181c4fe8a0112ce38b402e89cc887b037c43d4433a07207b202dc43300b630142b18455091e507c4068bbf1f5210f44304455980a29c221ed1c708a910ce6028c0686cf16d4711405b887a2d7421983672c6e007c62e8bbf00b620140ea443d96ba10cc1b38c5d218510ce3568bbf19aa158c3568bbf16ba10cc595835b08791ab65ae843318be2caa219cb5d04762efc5368bbf16ba007c02d843303aa202455280b080b72d742fe85510ac61f1c1ad86ad13de259c02d8c0d087b1fc421e85d080b7016c66a47c78f7e2034953805b0f8d116e0268ef10161016e2fe855116e628cc7e58b9914f2116c0d28bbb1ace2a4c51e8cd90f021c4422c953500b625c42c4897b12a51f1e2fe8551185a15a44b3876313de2ef4403938c8d5b1dcc5dc88190bb61efc2b1824106b61ab43f8800f0ba11ab61ad85fd0ee62ee4408838b0de635346f88065088e480a22dcb732aba2e6222ac45b15e22eec2b1818f03aa17f43df88190c9610cc247826108aa35bc53c8c231bd22cac1c58e5a88672dcc2b1818f0866075222ac5830ac6063c0ea94111422294c00f84331ae110f65b98563101a1efc3568b0f08aa0d4cb12801f1c16063c219843c8d5b158c3df825916ba117e1a7948b0fe2003c40280b488b729b45e2445596e61cec5e08a1116b910ce2a885fd0ee62ee45dd85db0f7e2064aae8b9908aa259c2198569185a0d6c52e93f088ab2eec3df864b146627bc4fe8e330ec61dd4634881f0eee2ef49818395872a1982219cf990bfa15444b3856919ce30b21b2cf39160d03263fe80068113001c3fe800706ca456c3fd884b04ca02246ea88f4811320fc52c932d04ca2d945aa87f90f822d8c219876116c609943e080b116420bbc41f8a5915ce287c00f8b5f08aa536c5ab80df01920e341c789cf01122d6419b865908be1b6436d84ab18b62204497882708b6))) (q (q (ReplayFast.packedGroup 6 0x171e4ec897b0bee3f6c50345c5ac361bd22c6cd7b0af513fe4c989ef13fa393c34a881109fe138c38b450388a238ea27cc479233513c637a822b2369139627286010bfa289c29c44e5945e2e14307853889b70b9c42d83cd0696101c6c39120895b34445c281d51766037c39a8bab067a1f841868fd118ea34440ea8bb3170a037c2b5856f101e31f224dc79d0fa1124e14d87991c8501264ec80490a122ca211ac49b0469117e4e091f10ba9116e2a285bb2592573c76c86c705ca078443f801a8777201c5e94367831652f400d4365895e17ec2f1436193c238b44eb8c5b26a10d561a185430a7a385cb0e412fa58e21441aa812f03d20d347ea412fa58e21443c08ec3258e0d541b08781025e0d9c1b28359151a48ec24e4367a58e0d543c0885109e21f421b2c819009a1ff49b84361a58e1e0440c83af17f60e8c80e84f10c5e4dc4720908705ce3d0a1aac361258e214440c8817075e0e8c80e93711e860d548434361a58e21443c08ec286ab4b1c3c08f6e84670b9c9c541a792fe25ec4b38cfb13221dfa097c851298e189203fcb61001e2d5c0c882f916aa069c2d58a7916b21184097801f00fe02c40268a8712e227ec2c98233104101fe097819116ba0d54404807e86ab04bc00f8191001e2d5c0d385ab16b229e42e28ae716aa2d845ae8557133e580c48290af12e2239c0e88a8713fa0abe66c805e825f003c5ab81a70b562d640c88b5516c22d7440081d5133e25c4535812e834f4524a144191907e007c0c8805d0b7a45240d34191ab8a01760078b56802754ec9b9400f8026003c99982af16ca3764009800f06c2004c1a48355101a158c157800f107e01743f894831c161ad40c881d51ad20d945ac4191869220244028191285a17ba1b2c0130692003c41f801f0bfa0d9432c8d6712e220846a08a2480bb004c02e82af04824ed21b2c01318ea330c61c435599ce004a157c00f284a004a148c0791d7108f60ce86c88463077c08981508267006c29e866d26bd01beab895330035004e02e800f101a01bc118801310aa3ea411e81d50aa20abc1488b7515e62c4402580df067212b494980b112da230c09981030f922d7a148c2af047a07542fe85510026003c42a8fa9046201bc02e829113de259c1b2873915d2367cab28c9510cd0a460ea85fd052207b2157c013001e21547d4806f00ba2cb45918739160108f60378e4c802701bc007883f003e20341578013101220e2009c1d50bfa1544157823100de0174007883f003e1a344e88d5306aa1dcc42c8c950e062bcc9f98d73047a004a1aacdd91aa50abe02e823100de158c40683bb03aa494470c85510bfa037c94981ed12ce27bc148ce39260508c600785cb2292003c9f0885500de20fc00f880d269620e2037c00f1fda01bc590800f19363fb441f85b12292007c0d3c1810162201c947406f801e3fb47bb806f03aa017441f801f034e3ea442a8b65290e2d545ac955d16c1069e037950b164207542fe8551001e20fc00f81a715ce2d6432c80139b3e004c4b141a78ac620341b691dc80df003c40480b100de3fb49558f77034e1bcc2168b0516420bbc57388a716b1069e0078fed00de2024058883f003e326c2f4406f8ac60eea02ec563001e20fc2e3805d188a4524247405d801e508c007883f269602c400f805d0302500c007405d801e158c406883f0b8e38646398a4080b724bc2ee400f801e016c415805c80b71a4402d405d80de016c1aa800f00ba1ebc092c8c91ecd017602d83550fda0174416800e80bb003c41a883d108239b202dc06f001e016c128812500ba1a8c420883480bb158c007806f00b602f4a43880110060172092c7af0f62006c8d691d6817b533c82180bd11921ebc35140bd8692521c66f84db01da51b205cc47f015b47bc2d2405b80de003c02d8607291602b4736954d017102b64f98e2d0ac6003ca45880103aa016c4068b59015a121cb0385d11cb22d92056c00f291602b436f805b0c0e27cc7168a79100207542a889e9125e178c34a84f913de259c2b3841509b23b743df80bc815b016c3038a7913e638b434a852300de003c0568b65107a3552056c05b0c0e27cc7168a7916b21a542918699001e20040ea855113de259c2b48567085a239c037852f0d2604945aa858d08b23b44866406f80de02b4007883d29163782037c291015a1fa40378231001e20040ea8563034e19e41578e3307160c747728f9f27da29f2157c6df015a003c41e8231291629e440081d500b627bc4f989671c5a2d9405ec0bd06cd069e007948b100207542a8805b0c0e02e469b89ee815b02b43f640b990064c4a056c349066e003c037856329162004406880323b901be148800f06aa173403780ad07162d541ec88410812050465140ad84620a442e6806f16de2ddc0918a79001e20040ea855100b6181c2b1880d1c66389c4f789e912ce239cad3892f0ace415c32680b90bc613640d38109015a22ca037c23114f2003c40081d500b601bc15784218c0e38946fa406f852217341188a79001e200402d86070ac620341c58421107a210451a8df51326569c069806f08ab200c955442185221734007895b0f7e0abe1aa82af14690d9e2a886071c6627bc4f489f312ce24bc71685670bc614a42728df5082a10ec4998d8d0ec612e2148c291001e4c8473640bd8716) (ReplayFast.packedGroup 6 0x1f9c0ea8bb306760cf458684e515dd1ea60df83b1009200441688bb10eb307545d9873b0e462dc462c8bac882f0ec44178048876307545d981bf1762105c1d88bb7037e2ec402487a918223a12256c34d1ecd0ec627e81bf17620ec45da8763175e2ec40ea8bb3100e12b475343b1837e2ec40ea8bb309fa2ca442983b103d22bbc19e884b102e271c1c583a316860bbc3d98b850ff21d644ce484b83aa2ecc27e8b29076207a4577833d039e17c431586b7170a253460b89e11932341c4578d68876306fc27e8a0510a607545d980490f0213f4594884b185e219c1d882e115de102c60b83c318e1212e42981bf176207545d989c710961b12272c24d23bd0fde16981cb0a3e006a0dfc85b09fa2ca40ea8bb307ee2dc44e08b0d067613945da886b0be21cac3f68bad170a21d40df9377129a32620dfc1d5176613945da804907ee2dc44e08b0d0e562eb43cf8bb710d617c42a2885b0f02190c40e8c63037d21d66b4927921f521ae1fb8b710a8a216c7c58aef13822c34024878109fa2ca40ea8bb30e562eb43cf9571176e0784362930b182d13960ea8bb307ee2dc44e08b0d10b613949cf881707661cdca338baa89cb0fdc5b8854510b643f461743f783aa2ecc1fb84e490ab216c77d89c687ef216c02481d5176613f459487410e522c345d682e7084e55c43ed8bb507ee0b1442a483985ce361a024c04917623ff4586885b03aa2ecc3e8854520110c164ec80432b1501260248bb50ffa2d0c0248bb50f7e13f4594883903020c12024d13b176e56e427e8a2f0c9a0124ac5464d858a1932063c85317f6559c20381e7018d212e29f884a90cf214c3158631185e18bc1d8958690ab0acc5a143cf879e5632425c73b16e11dd63ba86a8907307545d987231a562eb2415c73d1619203e02190c489fb1dfc5d883550686216c0ea8bb309fa2c343a0872b0e6e2dc45d68bab1d5205b42fd87c787ae587227ec77f176207545d982e70f8e13f45d682410c491fb60ea8bb30e821cdc5b88bf717551fa61738357080d1f263bc85388f8f1dfc7598bb08eff1efc0ea8bb32b0207545d9873d0e762c3401f8b708d470c3c11594fa8d2707545d982c50fce33ec4068a2f175236dc27f42c78d262bbc16386a28d2707545d98b0d201207545d982c50fce276466183430d260c6c18f92450716112c40885f119c61dfc04b86f9175607b43b984c326fe2ec23bfc343024608e40ea8bb304a62eb437c86248d2707545d982c50fce276466186931f5a0e2c8b388110896370a349c1d517660b143498ba90fce275c62d83430efe08146f58bb7065a0f0c70b886d10422e5c32191ea8eff0c641a18f25012e1dfc3dacea911b91dfe220869302462eac117876905522ebc202846d1d7910161a18e17080a56940dd93728d270d0c7928b0d0efe2374349477f8efe18a42bc844b16e207543a08bb28eff07545d985bb20111d5e04d862906aa216c3a186bf0eae0fb47158cc912911d5e1738d8b080d1b9e0f485bf05aa459c91d4235908608d235ac24116191ab653d883a8807452c2b8886a858b07545d982c5161a100c80946a3961a1a4e0ea90131765100e0ea8bb3058a2c345ad833f15de100c163cb0d03aa0b1c5d94517918e045c677955f2372145c2d241f792ba07da162c403058a2dc40ea8bb30482139639a8baa858b100c0ea8337176609045d584e517620b1438e8bac89cb100c1208e76880707545d98b2906760cf45868aef08062d6c27285338b86299c2998a0886cf170c1b3453383ba14ca272c1d516b62ecc5b8869109ca2eb2348c1d5176615be3948b7089cb1cec0be8bb0880707545d9833d15de0cec5868b5b09ca100a2b2c011225913960ea8bb323762eb43918729176205bc5b8440383aa2ecc19d8b0d16b62e5c2728ba908062eb450a8b43008627ec8a18d2b28262eda272c1d517660cf4577833b161a2d6c6878bb1095b1c8c8e38bac882f1c8c5d644039ad22e5c5c281d517660cec5868b5b101a2ea46db8403175e1b4c18889ef13fa1d8c408932517620e2c5db82e7108a53d2201c1d517522ecc5cb840312ce01cc38e842d0de62eaa201c9ef1c72562a188c96712ae0bf46e942c78e8204dc5b841bf83aa2ecc3ed87d1037e1e7c5d6872b161a0b9c5ad41bf8fb61f44163851f003606fc0e586430f022edc6f4838b16b607545d98dc508110c163fb8bb685ff0bfc182880f16b627640218b4303aa2ecc661893d1a2231d42b18a2f20d6100c2b4856f14de154c2738ef10a962bbc49b84ad08750a8615089d900862d0c6888c750ac63a3c188880f08063bc44a68e550619100e0ea8bb313b2330c49e8c7513ae28bc5cb8403240e4e446e9854b060224c420b84db8dae16e2188c9d91a223a3c1508bb7198624f44eb888118b6158c517881106220c24684860f09ca034c2b280df129a0bc4459916315022e5c23181c129e50a864ec80431686330c4eb88811a22158c1cb877710222ec415085f11a120c440698565129a458c26d800903d20d345cb888f16e119360ea87e71765189638e8baa8c031f9c4eb8cfd27221aa2073c36301ce05222e6c5cd071117eeab880fa8ba355c438945cda8ea0a52215c32b15b510a623b811f023a110c214842a8b97278471683610862017a020ccfb06c2010211fc2e7080e08fc76181bd2ae1)) (q (ReplayFast.packedGroup 6 0x20f4a1540a9996e1f0202ec05d04fa02a41328007048207b205ec7fb000d02d6400804880bb02f402e80b505f223e46a540b5817a01749da40a980ba02f4946405d815202d41a48ce719f201741328322816b02a41af948d11ca08a4838805c815302a405e8bc704fa032405e827d016902a605e83b10f52003c0548349001e001c13280490bd202f40c88fa91c1220dc798801f20be27f45008e2d09fa2d921d8c27d07611ea63d4827d171a2e2402e826524351f060c7804903221a042f4818f0092007c3248b5720be27f450089671c5a4b144e6427d84fa1ea43fc8349196e1ffc3e0482b850a1fc640280488f83001c0c88a79017a007c17c85e916c2201402485f7143e2d645aa899f11ce13fa13ec7f900b9046e132805c817b02f413e811b017a09943e091990ff61fc43fb801f0bd20124324881d140238b45ab85f3258a2d922fac89b0bea179a3f8c06d0ff216ac3fb8c568f8302f413287c116c91fb62f993dc8f833be405e411b82362d6205ec11b16b24fecaa681910692339c65b80bd10c11ea61a48cf88237553408d923f0f51046e3d488010322046c54747a98f5206441a4954d0ffe1fe4adf47a98f5255349a147a98092046c3e087e519ce1ea466f81031f9a12bc3fb87bba51e001a3d4c06d078620b400f90ed11e21164a32471b801e1c6a3bfc7fb00911d660368f4480ff2c8403f871b8fee001a357c7f9000d149681085248bd306445ae438382b20e0a0c8c089001e2d5c2f489790112064459045e98bd216f48a445e98b7a20fc00f806d016232f42f442a7840e0a9a349c971133d1a065ab85f316b919362ab93df0b1d01b6404806c87631fec064c1ed000d01b6401806d019102d613292688153001c13288ff11222f1c3938b1080db193403683b101520d3c697810318ba201c3e08cf9101a012400f87f10b563f3453c8b99173a2e84a9e8fd881534d2c036864d17ee2d7400f80490c920ec432680b504820d4c65b80a8816b19341d880b50b5632f41d3c07f164102d63268fb9076202d41a48d4d1f3e25a418e83a72b2d115e4fe88e71a362d6205ac3b1003e012432480a980fe2cbc05a8c6101510ec640680490c9a4d2ca4388070762115c94743b18c9a201c00f834f18ba34bc81f8cb702063f3489c406d8c9a12c42de81912696311403688071fcd01b6326834900da42f4ad6822307620c6a036c07900d9193640387fd000e003c760800f04762d5a312cbbb26522e2a2fdc5510c923f5c59195b115d1017602e800689fb007c2f9864906a6507c704869916b2398c38d8af2899b02c45a744af803e2fb223ec4b5095e224a20bc3311c3a3e7a182c5391fdd051e08b900b0b4a11f48e98fdd066a3a740a388eb02d6349a163c347119e578cae9404980922d6a162d1cf0b110a86239801a83ab0bcc2dc404983aa2ecc1638b2909fa2ed416287e713b2010c74184fd176a0c145d782c7165207540248bb3058a0a845d684170fce27640218b4313ae316c40c85fb176218943c88cd9103e3cc41e18ef10ed22eac45f8d75023e3a740b580d10b3e1334ac1462580922ea40ea84fd176a2ecc16282a1175a1f9c4ec8cc3058e2ca41828ef5145e2ebc3b7877100d625742fd853900862d0c4f08e2d13ae316c312808b0caa06ac34e8a150a621d0458646258d22194c2c44305858e2ca427e8bb503aa2ecc16283050fcd17ee1508bad09fa2ed41638b2903aa2ecc16287e713b2010c5a18a151055105e1508bad0bf6105c5db45fb8c4a17ec0e5804905422eb41638b2910321a043268b430f160182326c04909fa17ec0d18643176a0b1c5948ba9145e201c5d7864d0d2327644eb8cc318b613ec40e4625975617ec0e481cb03aa0a845d68bb30e6e36a458645fb809217ec34382a128f62eb22fdc2a1082e2eb22b7c3c31c2913f61508bad0fee0b1c02487fd238e01345a1449d849a3c4c70b8e1485430a845da87fd03aa2ecc31282a1176a1fdc2b782a1176a0b1c5a186fd03aa2ecc024804d09fa2dc43fc872317622144173849d1d86476476582d317f601ec6ad88168adf2fdc34844fd83aa1ca45d942a1858e2ca41508b430086276432642a183aa2ecc31281d505422e145d98bf70add0e5e15d805e85ff33642e542a183aa2ecc0248ba9058e2ca416287e713b2181c6618811072e200c17f81d517660b143f382c705422ca2163c2c709fa1dfc5d88851075e01240ea8bb30686572458687410fda1cdc5b8849d17563aa45468816858f13f40ea8bb3009217ec5cb82f917522ed416287e713ae316c20b8bb71e6221b434983c3234e0b1a2fdc6af0bf613f41a1847f08fa094c12a903123491ad660d90428bf713f435781d517663734126877f04aa2c345d887410e6e2dc45d585fb085239ac65646af8eb213948e88bb11c2e13f423f932689fb07545d98bad0e3a1cac35a8baa89cb0d0c1964417945a01243fb8bb503aa2ecc16287e713b229ac5948b5b03aa1fdc5da82c5082e09445cb864317660f646568e1502060b1c12e8b84882f1fdc5da8b5b07b21ffc8d48dbe85931e64389829b0592201c1fbca390de90ec61d28451124a1be21cdc54510863552055c0ab129106fe3e986af0fa901265ad804907620fdc0df81d51766105c5db80490762147c321878109fa2ca43d4929f07361eec40e89fd19f6) (q (ReplayFast.packedGroup 6 0xf0c2e485b70b861a840038b3b07c62dac29d8b5d09922d645ab807f08b21c142518825085a27f44b387fd25f101fea9b8b6a800f000c1208b21297a17245ae85c316ae2d9c1b683e9000e1fdc6488b68803f16dc5ac85c316ae153c2e48b5d09920d44a8d8b6104822c8404f801f078623241f08b6b167654dc38287011f6d007e1a8832e801f0144a8d8f59297a003c03f8245003e30d40a8809f03b21f142a094e4803f044c00f407f80a209d419991df043a007e3508eb126d9003ea5e805127821a8461a853b13d60cac253842504ea08749b640079e6e47845b0880116ba1fdc5b48637100201245ae8f370e522d547ac805116b2132422a85570e522d5419b88111c4e27bc0e788e70d0a346c3808103062205442e18b568007000c07f800f290e02c403f8487019235aa001c01f01622f540018bc7017a001c3fc9228817b007c0018bc70162276a001c003001e03fc03f80b1090e23ec9da401f80fe1cb403f801f0162509a00fc01f0006003c07f88fb023602f40078003032203fa08dc00f000603fc47d80b10aae48fc02440bd8162063c88e401f803e000c00780ff06b6063c65b80b101fe003c0018b0b11f6447200fc003001e03fc424835b00fe160c230811b003e02f41e1832f0206164447389fd031e001c53c80b10006003c07f8849003e01fc4b78bbf0e3e057a0c7cc6f0005057e0588003001e03fc03f8725211627d458b40bd80fe160c0588003001e03fc424815f177e55744b7804914f202f20afc90500fd03fe007800305da000c0078c5f001e000c13e807f171e003c3b98b8904824842058c23b000501b6248840c80b357cc40b400f80060164420800f00da02c4a4392bc80b331b4001400f80b2000c42b87eb0006003c0c78059286e200403680b10b7a013202cc00f100a003c400801f031e03fc0af805881ff03fc0c74059801e200402c87fb000e007c03680b1165629e4791826193f64cda02cc00f0ff6001c400801f00fe121c03680b100b24cdc9278f2313f5016600780030ff6001c346818f1bfa29e2007c00f00b21a341308b250646000c1a7800704ca51a43fb800f04c201b4959434f964a000c03680b1069e1ffc2118a11143a1d8c11d8b8e869f01b4058804313221a3403f84870006007c9a9943700c10c8e03680b105de2e2c03f8d6917063cf46cd89711396010c3578b8c84c31f94130811b095d09860018c6f0006098440c80590d1a01b4058800728ae0164024807f06461c9403f806d01622ccc5d080430d250c8e02480590bee01fc03680b1165e2e745ea804313223772130cdfd0005022608b8d59201a146c70b832e80b3003c00187e500b202245c385ab02be4c84257415f8b56000c03680b110321c0c52992bc811316c400780ff011231145c74089907e000c42c806d0f7e3dc202cc00f000602245dd807f090e23cc3928059161d022604484b1164902260078003011212c45c54089809220fc00f800f02be01b40588089008625c46d2807e82bf000c2588b82801f003c00387f70006003c003884d011201b454480b080ff01b4058815f064601fc5b6800f0112001c130800328d20132191c00300fe057c5b682ed801e09f6a4d800684c301fc0af871b16d9057e08d807f02be000c00f806d01620d3c550823b18de38240c7848f000e01240078b8317162e3cad989fb0482010c592415f80fe057c13e806d01620984026427d8006057c11d83ee82bf000ca1b8c6f02bd09867f4800282bf001c0078ebe80ff000c03f815f04fa0bb40c8914d0006556c2e083230006098470c801f06a6000c03692bd01610d4e001806d1f8e02c2191c06d01622034a19808900990bb613e85c10006556c176800304c24472176ce45000509f62e09321000506461ad8cb682bf01fc5b78d17196d03fe258800280ff000c03f80ff09622dca07fc5c111de000a03fc003069e33e40018c6f00fe046c00f948701fd046ea45800281ff001c001834f18ba2dec03680b103022c8c87580c989ae000a03fc00304764ed45bb8007000601b4058943716f601fc5088241003e2c8c3c380a9808627ec6e5407f9112001a02ec08b02bd000e02e819100da02c4001807f0b6a452408d804c80ff09f42f485630762063c02485f3000601740c887e501522d8407f83230bf601fc25740a984fa003c003800305da0d4c1d880c90fee02a213ecb5704fa0d7a191c0c916c909f613e8353000632dc5ab427d80ba064403680b1009a09f424386fd00ba01fa13ec6fd01920c8c13e8007074e115c8a6888888af017413e86fd074e01b400380c90bd206449298801009217dc7dc8c84874f000c2d5805d032201b4058914917ee01fc026427d800650cc13e43238006032402e806d16da16d48a492b30fee03243ff8ee080070c8c0c8806d01620ec40c780491ad20e9c17780c90bd21f9408d801f1e622d5c82f8b610be627f422b895700061b2c2828b5887630c8c5ab871b076109f63fb827c8763521c13e43a780ba2c82191c0c916ca0d7c191914d285d0d7e191914d1cae01545b0835301924a121a4c7530be90c8e08d827d80da02c40c8805d0099046e3ff87f70f76032608d80c904fa20f48a38f8728b22a6213ec06d016201740c8804d290e0326132811b01920174003914d074d03260c880c900ba1d62064c11b228e) (ReplayFast.packedGroup 6 0x203c59987ff16621f6442283d9165627644ef89e11986269471687f7166e066414281ed071622444198b2f0da622543218892912b0f649de802900361e0408f80632a0e1692449c84507b21a5434c8523039e4b2499f840b00360b942e2806291232cac50b8b27014e171a1dec7ff077a1fdc90c43bd908e0f643ec888f16020d6c3958b2f1b420ef477b488f86960b9c6be8c15081920dea8d8b00901f1efc3fb8b370ffe3f9a400c7e706b51f961ad8007066e0f643ec8927065d1f661ec88450ffe2cc41ad8a17016a02843d285d10582586432185110a362c9c3fb8b2b166e171c3f387d905ce1c44147872b165d171e2ab876f0b8d17463d2802889530be419e885900862bf2167c363081e066c0a640a5814a17420fac11717fe2ac480541e585de07d20c5c5af0022414400d40b3a08a0b3caaf407f9642001c79b833d15ce20040038f370fca2d84590833d15ce203c41b83370b06223c5aa80511e1a17242a284a90f8a14742368e7f01665254216807f16d622440f28893031642f49e3489396ae0f2c83141e58b9201440f284a891232b9c2a285c900a212a432c81e583ca01ec226950283cb079430e86c0911f1f943948b60906f11649568f0d1d9e2d62400c80116b1145e41b8b60864b1914192407d8cb201f2012c0250a2d032e1a180ca8f87193c729442b879a1f0a193c32708551a2e1a395308bb7176c345463d8bb618f2405c5db10151a1e2ed86868c7f176c31f46398bb618e2010c5db004122262ed8a5e8047176c01144d18bb61342269c5db09a505ce2ed817280934b7c024416982d20122263c4c70091187e30f80488c47188c024416582ca0122310c6210091130626080488cf719ec024466b8cd60122333c6670091199633280488c3b1874024461b8c36012230cc6190091185e30b80488cef19dc02444bd897a0122265c4cb0091131626280488ff71efc19143258be60c9203ec55700f9145e1a3851683071fec0c1423f86ae08fa43fc02513ed0bae04e82ea8f870d348bc43958ef21f0a1c9c39307291d5e1ab87568317170c0c5407185de01c22a6c077259d15262a4854c90eb3e0c21145ad90a257aa088c5ad022120ce128883283b307642c840af8b7602ba26fc4df1db90d962a8836486d300b4540410786d2127a000c001020d0aae42382aa90df4b741a74213846a34b2017c02f042521ae4298fd4806300c44374867a9ba13323f9c0310fe512b670b84ac90cb211476f47ef8b521fba431c34326e5080e3198202807b00f41f14861a96a0d6a42fd4d50b552176a7385aa90b34eac2664857a3e616aa426d10f0845212e79084ae90932fcc1af484197ea0d6a41fc425133520f60de91a2851f0a3c2d8480f96ca1f94406c72316c11f96590833d15ce001c79b833708321f945aa441980a2172411884188fcb0cdc79b8b21067a2b9c3f2811319691f9679b87e5101355c469547e58e762d9220cc24d00a22032003cf37066e2c8419e8ae7000e2d8420c8b65137617be028928488333cdc590800716c2093419e8ae71a5646ec3cf957116b213245b591df1012203c5b44139a1ca2abc3f24007800e028e3948b54801f17bc02440079e6e2c8419e8ae7027209241228007022610649b6846d00a220dc29d84a30886540a003c837001e2c8479b833d15ce0cdc04f8051186a1c745af8007065d003e09c8f370492028c41b8f3716420cf45738337001d007e1f08b3a801f1c745af801f001d203e1e183e1101e2cea09ccb21067a2b9c19b8f37066220dca5e805104ea044c20c853b2a06014410e936d08da04e241bc72316c9203665a9285286a552a404cf37066e2024a8d8b6090131fdc19e8ae71e6e0cdc5b5872916aa02cc2e18b572a06044c2c184c90a9e20244fe88e71b362d5400f80b290132d749928f62816702cc0079502816752f402882310a8a3c34427962f016520161f0832e900344b400882490fc91fae3948b2280ff52f4421807e8fcb045c1a883308f832f9c211872317b11eee3ea87d105be1152001c00321ed117e001845e8f53000ca7645e1800617820c1c00303051e9e00191948eb3000cac1400580060012040c00301011c6e00190e0862f000c18b40278006009a381c0032add1abe00195628d43000ca754693800624a231bc00320a917ee001935c8bd3000c99845d98006485a2ebc00324e1175600192c08ba7000c94e45cf800621922e0c003224d16f60018d468b6b000c2e7436b80060daa2d8c003163116ae0018bc08b23000c52344fd80062d9a26bc00310c512c600185d28923000c5ef448f80062f9222bc00310b91156001885e8847000c5f543ef80062df21f4c0030bad0f8e0018ba28763000c2ea43a7800617621b3c0031e2d0d7e0018b9086b7000c59a435380062bea1a7c00317ad0cae0018bcc8647000c5f84311953e0f544cc42ed8c921fc213ec8090091099666c87f48477201c26641d9946e1c7451d4199966e17dc59540c39e76155c06190d512be25dc2f241919986200402492ab050a2d145358b2a831f01442e487c482bf000c91b41518a7e128a08dc003244d03fe2b089c4819343cc16080bd8f4e006a058c66f06960b9c1ec8d95277a0b0460a407f80a20d4440085450b92573c11886c70d7e12a40cc84f306ce18fa003c00316ce1cac58294bd00a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c0af880f0b9e05640ba85630d9a0a5c02e835b04b608fc27e43498cf619dc00d423f90a20ebc1878f9b0efe08fc40b819d0c7201e411786a5208a4e6a12dc4af07c6153c4af896120ae040c12d83c3195a13f212dc95724790176257876d0ed61b342d5859104b601743c7879106920f8c2a7895724da246c6408961288e415c29c86610b1206b41c343498f0213f41a485b10e7234a41f741f38aa21dfa02ec25b095e1db43b586cd0b220e041bd81f306fe15542a98373104e08444fe89fb120e24644d690b5070e01ac2ac8955119601746d6437f895e1b3471841f38d9a16ac2c881f286f71db42d58591078a0f1c3bf85510be60dfc1a9837b119a21e47a6437b8be615441bd897f1ff10e0625786cd0b5616441f1854f29c2255c9368e31135e320461894470a02198212dc4af0eda1b342d585910e9e096a1bfd1bb0b621ce481d83ee86f703844b389070ada1bc485a43738b56164471888270d5627f42898967120e182485a86f10f110d264288ec2852f1b7c0af8591092216ac366876d0b9e12bc0ac876b101e05d4001825b83e61dfa0fec33906a507ce2a885f312ae38c44bf83c5078e157c2f141758dbe158c24884af0d9a16443f082ef06b605d400184fd10a20ebc7d68343061e205c2de877f0be2067431c84b500f227ec41383c309ca323c352415b8206045c0ad41758dbe12bc36684fd05de0d6c3f085630b56164442883af1f5a0d0c1878817047e16f43bf85f1033a12d431c897100f21a9411783312736040c822815ba11e0f8a0acc5cf0dbe203c0af849106be13f442887fd099a18d40fe881718f20b940ac82ef02b5056636f880f09fa0d7c0af88510922173c31a81fd102e31e4172815902b70d6c91d834300b1056636f880f02be13f442884910b9e18d40fe88170be20d7c3fe84cd0efe16f4257876d0ed6164412d838f0a26056c3c7874f0d521cc4330898302b224841c3415b90a2205c63c82e50c661dfc2de8491095e1b340ad81751d0238c4295882882b716443fe84cd071e152c17c8851102e31e417285f10efe16f424884af0d9a07cc0ad891d123226c44fd875d096627b20f9c77f05060dc43838e3082b71334248815b096630c44d989b112ee27fc2f38373104d056e2c8854b0a26133424886df0cc20e1c0ad81590ae20ac414b81f30e0e11f46188f410bc5096e428881718f20b9431985f10ffa13343bf85bd095e1db43b586cd0b5616441bd837f0b6208541c083091212240c4d88c67125e0d24259875504b50e0619b840707860e021bfc4af0b2205d41c0437b8f1e1d3c35495cd04b507f63fe84cd0efe16f442884af0eda1dac2d5859107160ebc1ad82ef06f61e043c7874f04b6247c4bb81fd1d8616c212dc38506fe055c33041fd842a1d343a787910f1e0bbc3b6876b0d9a1aa42fc85390a2619842c4838302b2246c2fa89071146096c0fe437b86be0dec2ab83e30a560fbc8e388758e7216c21bdc4af0eda1dac2c882ef0d9a0e049368957078a0f1c1bd46358dbe057c407835f09fa1ff4266877f0b7a12442e784af0eda1dac36685ab0b220d3c001863507160ebc5fd835b05de0e041e283c710ea49b44ab837b92ee26bc7fc88790eba0dec2f548758aae0f8c10188318e3e0fba1c0c8271c6227ec2ae89190702244c1bf463590a2205c63c82e50c6a02748ec463590a2205c63c82e51e1e18d2414c55707c518d6428881718f20b9431a87b19c2e482238cc7fd09991ad61ad85c11a5616c21a4c75d0bc60a0c2ae83488d531e3c3c8874d0bce05640ab86a887071d3c1c1873086fb0df42f545cf8dbe1fdc0af44b592f6173c25a85e2890307b42408f5c8b9f25ec4be85dd05ea1d4a240c1ed0e3a22321f3c8790eb90f962d4857a84a30f240148343108a08d435a40b9877a1ffc3fb880307ca094405c883310520f9c09481ed23522da21f3c0b9234e0944694848121e636841f391a904aa37c47f5947c890334a405c955f04a212043d884e523960cd48eb87190b9e5134111859900360a248c88321231e464c9cd47b18172469c12a801b023e3194448811b10e9120623f871087cb1fdc3ff83bd07ca469c24087b1013e02843d7882d01f6224c1f3c7af07ce1c423d8c3bd0ffe1fdc1f291a70f6220b60f6884c8fcb210cb0c47b1877a20c43d8801b105a1bcc221844d0dea088c3f2482d877a0f948d3882d10621ec400d83bd07ca1ffc3fb848110521ec48d386f5230a22441a18f8118c922464488874912753bc7f84831877a0f943ff87f710621c42448d24d1fe120c645d91a7105a20c493b948090631bcc3898471089a1bd412987e584561f92416c79f1b421c4471a82530de637c400d842524ee011424a8c6528f91206211815f02361e7c6d087111c6a094c3798df1084a0f9c240801b1d521f9603d95e124d50f9e28d850f23521f921f2c8c907ce20c441683e507b21fdc3ff80fb26ae2a5438840b991921ebc12880b8901f12442478761065520065788d1b15d91f961208df112951f665d2842318422e4a0c8c1bb06b61a34003880113b21fdc59b880303210ef659081bb877a203c599835b1122224c3f387e5066e203c59987d9108a0f641ad8865277a4da400d832f160206ec678489391220ef44078b330fb221141ec835b07921f9c19b832f18364f3a448c0b5077a) (ReplayFast.packedGroup 6 0xcac379842d02ea16f43bf85510abe159a23ec3e30a9e377c2b0896282eb16ac30385f30efe108a06ec30106be16ac280856d00ba0cac379842d06020d7c2b3896306020d7c00a85ab04fa19242a88561092100962aa84cd004a046c06e402584b60174248801506021554266835f0a0200920a3c6430cf60d2434a95710a461eea084c1751ae900962d58109004a0d7c2d5856112c611f44fe89fb12ae25ec3a8856d028e0d7a23ec56112c60d7c40e874b0e9a257c4bb856d028f36742f1814706a500963df835f0b5616441f185e10a9e00942b08963131e15b46ef847d0a0a1a54328881d19b2091c244874b1bf115b630380dc8ac3316c498874b1039157e9fe89630ea243c22aac0610a6f13f48e3825a89f7110ca3380e783c6039a271c24d2b0911f62d5859107c61784454425b802a0c0412d827d099a01741958015060211f412d8491069e1b4c001835f0b56138c211860704820d6c2ea8951072227c42aa85531bd238344d886550ca60f1427d44e389c60d7a27dc561000a25547ce425b89220d3c12d835e88fb11f42668491069e0c041af80150b5613ec280c55104f913ee0848fc089d30f8c2f0933889c70d3c2de90f90efd11f62d8881900ba0cac02684fd06861bcc18b83ef0823113422183dfa2ce428446e43178e5a0d3a180c05d0656124427e83010846046c3b8876f062e13341ef8819084616ac37984510822013420bd59706863c92208c34f0b220904a72835b02ee010c29c89fb1eea34f433943df97ee22646a783df05ce53946b080ef08223a645fe44119ac2355c555926b00350f7e37a84cd10320f7c111804c87bf353c44c84cd1032013404b92a8862f0c04211811b09fa0174195831711320e0e37a91211a9e0df46ab83cf040e0e0c45f42078dea438c1038d7f00f6058c1c44383813a05ac1538388870355c43dd91a486fb2fdc44c8d4f22421bd41e6894310fe0a9c1c4816b02ce55c4a44807b0e22143c32b43178602108c08d84fd00ba124413e834f08460cac2d583170b622fdc1aec72d07dd0c5e2fb834f2a1a27ec66188110716280471685f70c921a640e783cd267d0c0602e832b09fa0efc18b42f787de06b639685b082b709f426641098c9209f206ec7fd0845019608d8064816716a42278ce311ee298c7078d1500f218f200ac01509f901963fb8422804b138c27484e7269a28a200ac7e10fbe017419585ab0922164406e8123002a0d7c1c084cd05ee0bbc1ad802508461dc43b7860700ca02cc1f185e1096a25c44c889fb1a36040c632837d095d02ce2d584230c0e0bbc1ad834d0792557c25783c30c920c04410406588460d7c05a84af0b56181c177835b069a0bdc09187e10fbe26341808971132233340ad843100ca557c0598349208a3a1c1e1919f1eea0d3a032c7e107c61784132858e804b1334177835b069a0bd417b835f024616ac2c883af1f360c3c163835d01a6088c0328411088e177c01288b307c617843bf87e10be6374c4b18881125e415c2f281ad02110e061c0827c86031f843ef89fd13f6259c661898d0ad22044180835a87031ff42d5801506be17cc06e8ef10bc20f8c09187e10fbe12442c8842310061d8c257887b12e226444fd80c320ae0df666c843103821fd200ac0dd0fc2017419585ab0922164400a838307024cbc1ad82f105e63bc41f185e10ffa108c40187710bee0df21c1c01500ba0cac06e827d07031334177834d06b6235407b8916802b03741c086210c3e09f4266801505de0d6a1c0c0dd00ba0cac1c084cd05de0d344db835a870317c406e87e100ba0cac2488591265e0d6c17882f31de20f8c2f087fd0846200c3b8837d97ee0e041f7889f08fa16542f189d5206d0abe32484fe828b150471040dd89220df4211877106a61f842d5859101ba17c40a2835b05de0bc417984cd100609f42578649070211f42f1897b132227ec8108431055e20820a2c0dd06fa01741958343136e19041b940dd86fa108c1a987e100ba0cac2d584910b220e0c1ad814507160e741d59167075a133475482f705ea0fbc1c2835f0c0e20444f789670ad2159c06e842f14190e162288925199d0e0e24884230ee20d4c3f085ab0b220bbc17882f3099a200c13e84af0bee19241c0847d0bc625ec4bb899113f627cc40e902109f50e0621187e11cf20e644f486af125e55120a2c37d0846046c02e832b09220d0c7d6831b04460e0460d8383070a4b9c0a28ccb274a54a4405414591ba3aa42238f95219e17ec08f859902890e161a18d2f18ca202a1c1c2410686164413e84cd05ee0bd41c288dd07064b9c04b8863082e14dc745438391323e521c0c05d06560d0c18d82231f5a0df4211811b092216441c084cd05ee0bd41c1838582ee578444f84110b290e0e42284af06860c6c11182411f5a0be42d585912b2e0d7c7ca8607281a4b9c4b3832f082e13fc1eb95ff0bc10e067d683431a5e332c97388dd06ff111c379437d8fc2017419585ab09221ff426682ef06b61fdc1d784af0b7a1dfc1bd881710a2123c4558db113f625ec0c1875506f90dee187822b06860dce63b8a8c852f1f8432486131039016e02d896280bb1b7c0af805d0e31096e2d5864921f108fe55583df04aa0dac1964147828e05d61a487a31c69017636f815f0b7a01720acc3a70b390176248876b0eda)) (q (ReplayFast.packedGroup 6 0xd5498784e504122a6a184c4cd06a612441a786d30b620e2c42d85d10a7a4ecc362883d07f60ff4197925d1a4a14640078551052a0d6c1d7880a852b037c19c81e483e7067c066801510b6057c19583a3075e2fec42a84cd06b6150c0f081e90d7e0d4c7b785af01be55c41f7834f03e629120cfc0cd002a0a5429e8215002a0a540cf82cd069e0bde29e885b1e1e1f4417382e50a3a16c403d84f3020e0d72166c0150a7a216c74542958ac6033400a849102561c6c369834f052a0a9e0cf86f518ee505214ac85b042a150c4e384231eae0784743870282570f8c14a854f02550a5600a835f052a0ebc8b383ad0756057c3148384852b0d7c00a82950c5642f44c4815e852b0d6c1af82a7099a005406683e3051a12bc70b885b1e320a544e3815f04ee1bcc37a887f24ee0ab45fe822c852b216c2a192130d8a3dbc14a81e12ae10a9e066801510b644841cf86291806008a14ace1710b63dbc5fd84e10f7a150c42a820907f60cb213bc34f002a12440af842317ee010c1f789a108c21cb468185b1046e0d2c17391f100aa09da146ce1710b646a422d888f05ee0d3a095c0cd002a04ac1ad83af06aa459c0af8c77042b216c362817987fa1f6a095c3e30716033400a812b099a44841d1815f009616c40bc83530046037c19c85f109e6367c4b68885143105e642d84ad03d234fc1ae834e82570be41f1838b1c2e033400a885b06da0bbc9d08963120604ac0af944f06a607a41a6950924160b9400d83c1022622740e6412b8ac60e2c42d8bfb0a8618bc36286bf03d2117c1a981790b61033600a812b02be1c6c06641619c2e102a066c85b019a1fdc0b083530ffa13343bf832b10b60f8c2ab828d1c2e223c2ed85b103c20724679832f06b60cdc17793a1042a240c1848e05071608041af428d86a61ff4266885b0a7a3c4428f82e71ef216c4aef881706b60e2c9d08215067242620b0c7fd099a1dfc321885b2bd207a41a68e8706b621ac90582ef0022006c1f185ad065e040c326412b802a0584139812b0517216c066c01107aa0b7c14589c7102e150c06682090b2e0cb41fd874285171a9c40a840a84e7216c2a28ea90fb60f4c4e3412b90b61dfc3fb8f6f01ca1bcc37a8e17111e176c93b81e1242a37340954161802a216c072842302c20d3c139801b05be1f6c2a286b107de48340d64273869e216c33a92151d8607c417b416190b63d5c6c981e1039232b474e8161045702ec37a4161849a26aa067c85b019e385c29e86c507ea3c3a067c0cf10b6058400d853d276601ec1728f0e82c3216c0f0840b267e102436281cd0b6215143e7832907de1c4c18b40cf899a216c067822b03c2058420586c5095e1f3c3f2422b803605cc29e93b282c3216c40b842303c2102c20486c50d860b9419b83430a8a01ec1ad83ef11a6010c1af89710b4e353c1f1918102c236946e6834e819f216c06781e102ca21c2067c85b003614f49d9807b1a4a2a9c172827f080e1e841a58e9e8047008c13e40cd90b6142c197404b90b620e2011c7fd02be0054011880310b6012c8e382e7012335f48ec404ba242150c3fe80cd06b6108c42d83530b620ce404880cf0412004436286bf039e16bc2d383ef06be012c06f91fa84130b7c16887d6819f44842a183cd10b6446c19a83fb0e86165c3624091a242216c04882df1b0d024689085430ffa108c42d80910d8a07841fe822a812344841e6885b1b0e0fe46978a8303923d5a011c0150ffa057c066835b079a216c1a982090816101c0f381e1066e0d2c2d8802311120e24145828d012201ec0258ea907dd008e1e6885b081607840f3822b0fa6028456182cd066a0e2401180ce8457216c8df4209802a1ff40af820905be0f34115801b02c60e2415386f48457216c29e896527650826066835b06a60b9c2d8833905be0b941e6885b00f6150c75483ef009608ac04883891112071430a409186a60a9c1048ccf0df20cd41af842d0206037c2a88090845708b437a40cd879a216c1a1839d199625142048407063a08ac11181e105be0a541c4827d0046033212dc53d0cce1b1206ec6d901b905ae0b581cc8467216c17381e11b0e55f20bac165001d037636d836880bb216c11982e71d8601548ec82d104e500962a688ce802b096c01284af0702124402e801501ba0cac1a786d30b5602d41af85f3016a15440ba86f28913234c1ad447d908a0b0412f90430cfe20bc96482df04a2151c03b92130f61097e9de85d10036475c08f825704be16921c0c025095e13f402e832b108a03741a78bf707de06b4180cbf705ce39243794175885a4ff206ec05d06560094257817504b61bd46d0879f0de61c44180850f01b90c0632b87d504c6586a12dc02500ca12ba0c1cd611a5609345fe86f30f5e109461b88c9008a0cd20bac025095e0be405c40dd892a3faa012c05d065600941ad8d4d00ba00941ad832b1be20174248830106be03742668175065616ac2c8825b0236123c45584230ece1d942de877f0aa2060c4c889fb1bea14a441283ef0cc205dca3341838efe16444bd84dd0305096e02e801509220c041af825b004a0d6c06e8175065614dc40c86f3085a12241c085e108f90e063798d571cce202c08485550abe11dc41f8d77070219ec024800e8abf517408f88628aab355c3798455276e412441f95988913) (ReplayFast.packedGroup 6 0x203c08d842300ca098493b946484c31fdc3799465085a113422c877f0fee12bc1f1865909fa271c2f8906280cb02c4407811b0846005405082b100ca09843798183089a1c641b685d31be230bc1c242618162046c211871909220d3c0588065095e22ac06a801507c6046c21182610da61dfc19484af0cb24eb2130c491069e1b4c0588065095e03541f1854f091e1d943b3811b084600542c885f10c36196425a826080cb02c403242b18162046c21187f70162203c08d80150562108a0abcfa11449016e2ff815700b6159a158c48f01420ac40c187fd0ba637c4617831e8307060c271421d8e4a0d3a06ac5630162203c08d8423002a035433682c306662ff418b859d0b4a1fdc31d83a325421be410e8227023a30bc8cd8384874702c408d8423002a18ec29085350d660e164e384fc862f16bc18b4333802a02c406a82c30cda3c2c05883a286530d6c18fd5df09f90c262f88cc50c350b0e247847f08e60ac61a782958e4a0fba06ac0b1091e203c08d8423002a0c7c14a80d507de52c43c5873f0b6105ce89a830881ab158c23785af0de6113427e877f1fc2271c3fe8c2f0c6218446f890e302e6040406a42958162046c21187f728ca02c4407811b066600542d783170b620c7c21187f7095e22ac248848f0ece16441a786d309fa1dfc3fe8c1d0aa213342ce83530c86004415882c309ca0d6c17782951c62236c1c78371078e26c41f342c38b5e167400885a110a60ca41618385225210321d5c48f0e4e16c2199c31f01620ccc1d1c5b107de1cfc2474385a27e0cb44ba82c3088e2fec203433389fa0d2c6be8308863f385c27e43179ac21684189cec702390b36120854521910a466d283e284c719b4012419b909e205c3fb87fd119e43b414880a1068a0cb419791d9068a14f413180e51ce61b1435f81411371009642788170b4e295c2bc819b004a350c05785450cd1009652b819b0b4e213c2d092ad004a0a02153c83f0de50a36ab88d2b1c6a006c29e95e70fa909deab88d2b0e2238d407d927708f645fa136cbf71132353c37a82ad183e01ec1078e471b32250c935824d05d2006cab8853d0fa9082618f89b90d8a397c2ed4177876a0c4ca8d91b482cb169c30888be82bb14f474541558cb24cf2095c3471879033e8a887e2819b01e403a863e8163008c27e406397ee18b431488dd0b4e167cab4861105023d5c4114023802a018c1af8023217a0b94315815f13120572011c06306be033400a885b22be0d4c01180b102560f5470b83ed07ea14f4100925d02be146445c80ce82570054058885b0256271c3be88168257005405881e110b6018c1af80cd1e32057c2118f570256169c2ce86bf219e14f4241412b8256005405881e108463d5c031835f019a216c8af8023099a0f8c0aa801b051a0b7c257840704ee0d0c1ad415587c604ac00a815f016207842118f5700c60d7c066885b22be008c26680a10ba212bc13b835b0686490c3f48fad1536088c4df833282570054058885b07fa1f6c248801502be02c40f084231eae0d3c369885b00c60d7c0668f190a7a1af409590cf09061672058c06306be033400a885b22be008c78c84910d8a1b0c42a83550a7a169c0af8e17016204ac369834f0de61bd443f927717fa02ea058c85b0d8a14f470b854322be0d4c20582df019d018e066801510b6158c0588155102e108c03186c506aa150c29e835b1c2e102c20482e505be0cdc1a6807b00360d4c0118703099a047c46981650399018e058801510b6055440b815f084603340f081e9004613347ab806307b20f541fa91d880c7079c2b1885b00c60d6c1aa87e911ba082475485e880c712441a786d303d20d4c0f381cf10b6205c211856300860e4445e81770d7e09b42d8914f07de018c1f1854f052909b6153845e82ef07a41a981e7039e216c2a2854307de01ec8a782e5262a16c20aac0b1002a05540b0cc2f05ca057642d87db1e1e1aec0b041558be202c42b180cd002a216c0af842302ba0b348b68f571c2e12bc0f0933f081610241728337069a0d0c17b835306b6037c0bb83e30cb2367c46988c112c6133422c892f1b9a17740aa85cc82ef078442d9145023e35d474e8d7701761bea0aec0b1002a05741f7834f04da05da17bc6190c3a01ea136c53d0d76385c99f81ac82ef0d3c42d87db05ce06b20aec34f0846057c05880cd002a216c2488545138207c49bc87db06a6014c16f806307c6067c35b815d1c2e1ef420480b5100608d419b8489099905769bc83530f0227042a286d308461dbc3b885f10b2213dc2e8851d095e041c17b842d02ee18746ef889f0a7219644b188c518b6220449788270cb6030c2ee867302b9067e253851d0f89018e42d85450fb60b7c4e0937900a607c403185af04d902c60cf80b0854f44b41a589c1009607ce02a8f0500f5067e00a91e9054e057a058c19f0ac6033400a885b03e602c48a288bf07ae078408f878b0d8a32b474e8d750a8602ec84240b183e6067c066801510b6018c18b80b1225a0d2c173838193820154a1a91d8862f0f541f591d88163067c00a885b01621f443e9853d05be0fe4184c60b003502c600a819f03e616c40668063069e216c90a80b105be1f6c2a2835c8163067c066801500363f84011830880c7216c1ec80c9277a02c437a8a9b00c5082642d835b0686))) (q (q (ReplayFast.packedGroup 6 0x1fe40ca420b8e1e2e820cac1950efd071629f844d038905960b2820b0f5a0042105c165050e34120b2c4771eca05920eac54f103e07041cb41c5898a13d20b8c72f16c9059600890fa804b1fe401240ff81fe1e5a0a4cd2b0f160b4c2714025802a26ec5b24017971a2e3c00b8b8280431fe400a87f7004a00845908b6b0ffa2cec0308b5d000e1f9c4eb8c5b0efe192440e87811a561fe4252413b85e2075202bcbb90e6a2dca012c7f70c5604ec427814914ae169c308802500ae41fc45f82630d85009631591450cbe009202bc5a70c5615e45ff8057084a05942414149827618ac0a485bf02e2163421f41718efe16fc427862b02e2151436481df0bb6147c0f8414982761ff43fc8021029210fc100826d0efe13f403f81c516722e9c5a98be317b61f9c2ab86d328f107163f389d718b6071493d4149909e18ac2dd8148838b19645ac413b8c56071452b85a70c2215e41408bff00ae109400d80eb049e04ec16582b1041e088410542b1838a0a0408b862b0b4e15e45ff84250c22015c00d8a5701d6093c09d830728e2350a140c1c514ae18ac2d385790c22008483f8281181e433c22286c10ff2004433682b10906322c00a8d6111250ac612a82b106d60cc4196859b07cd0a060e28a570b4e1844010862b0af21a8432f844100360c1c140811d00ea0c8c23b93411e3a373a183c3070645099e1a885ee84071ea41a89548838b13f45b580210efe1fe418d89fd19f601fc3f3419b8e462e720cac8e9063505262a2868f0d9206542bd40218042233c319845b0292066c133840e82931fdc01088cf0c66099c1d4845b0292071422f82030efe287c5af8b6b15ce2d7459d8b5909921f9c86c83c7078a155c4ec89d7231a33f44bd88810b121a1468d810500021a5c20d893106f217aa10fd30124f5071601083b7076a02bc01088cf0c66099c1d4845b02920c84427877f0a9a169c3f389d718b622040e28b5f16aa2dac5738b3b16b20f142ab8cfd043d0c8601088cf0c66099c350421f944a3bac8c6845d000107165b58a3d16b100863fc87f708ce117c010914107ca188463c84970b5215f42208321043e0474626859f01a211cc0e28686892f0f94310845f0042450422d814916d61f9c4eb8c5b1102086c5ac87811dd63b4c25243e58042117c1f2845f004245045fb845b02921dfc2bd857f092e4d1442591170e221e04144c8e904372a4c40e86491731008622f845b01f20084101807b04362fdc1448577271e014c26885a913090a2622f821b17ee03e4010820300f6116c9c7828909a314ac88b44a589122d72144c4d7102d086e07c845f0042080c03d85a90c5602ac10f86110cbe006c12782890415008622f845b02922fdc010862118f215dc2b9938f00a62dac3f389d711022d642528eea8043086c3fe845f08b60524277877f0fce275c62d802116d60f56264927a8043220462d80f9018a572402984d107aa025c01082531b9a262c38984590f023ba440e8ba689a3134c90284d089df1ea4270d5c90645137625a86948437117c31585bb0156303c100821b0f5112d63228649174d1226324927a88bf116c71b8377294e0d14ae48fa716ed1116277854887730904449431b96c62d6400b8b6484eb328451e8b98833703dc0cd4267919e0ea422883b90afd086e10d92fe82930cdc22d814929fe546c0dcc24102ef2d7c0aec71d16c105260bb863302ba0cdc95880f708ce09d410d857f088a4db406881b90292099c532427582ee18cc07b819b08b6140c1bb419b889616020aed0c702ba116ca7f819b0452082699a8f62833705dc03b8079066e116ca7f80af0336057402a92cd04ea0924524419b82ba116c19b846706361fe45b194ff04524cd20bbc45b066e233c233831d063603e403d822529fd0576315884f236618ac98687f70ff21dfc42783370a8615342d38177041205740cd4177909e205c3fb817703361f443de82d11cdd116e3fc8014887f13f4207cb5f0e6a2d521fdc71f069d0fd60f485bf05a90fb600496272a110fae0db8a028473094c11c43e7a8de4ad21eac441296d0f4e403801486672a2c2ce423d80f6480c18e83b1047905fe30c82f722ce0b940bf840e83bb077419942e190a60b848f48f8b0a7e2fea1d9c7ff00290eae3b9848e863f16cc008831f112d0e8e31585bf0af211444e3439f903a36bc34a438587c616ac2f095130d390cce08a85b71e2902f642283dd108a0b9c7618f0f0179083e8c980f5041d0ca61cf83a123250c7e2d9959c85c3214c9c582e11a8901064eb8c5b0c9217dc02043178766519a073c0510886039c21f42c38e4e1c8c2d8421d8ffa4a220c1d337245e1c8c542412185f20cec1474065867a019457a40b1908202c443740d58e462f72058c33d00cb1c8c57c4015802a02c4407811b084601941af862b043a0484050818301aa18ac2df831709fa279c4e341218fee0b0c607862b04c213f44e3807908a2048437c43178c560c7a161c62b0b4e0352158cd2b28de1e2a10ecc0f07de087424740d58af211441c24065892202c4407811b084603541f1854f00ca0d3c3fb84af0ffa1dfc32c84fd099a12bc24787830da60eac7db809906b50196058811b08461fdc0324261a99a2ff2090ce1729f6586c1168713065a0cd43dc834d013a0482032c0b1101e1bcc05880d5002a) (ReplayFast.packedGroup 6 0x840ff81f91f36080c0698099016e1fe442b86490512207439e89fd1612259c62042898f0a1cf458a41f9816e07e4104c04d0ffa0e1a0fcc7f9016e07fc01088ad238e1ff442e884110ce0bbc4248289067a305c3d9820913b2275c1c6838f06e20f1c1e28d11135a316c7028709206a19f433081f90e4641345e942898e462bd213dc33d04f507fe1018021082e07fa125ce1702e507fe3bf820317ee092c06381ff0c921fe43f389d718b636c416d424b83fe19243fc820300422fdc4568055103a27f467d87e701620d2c12584e283ff1fe410180b7165607fc0c0944a83ff07fc5788b2b067a0a245fb81492995080e010820317960b841f9873516f6011c3d443f384062f2ca5c802104060b841a68027179602dc3fc83f306462e845df892b17ba1b345998a15049a2d342348b8f249245cc7db8459200d11a62998c7e87e746ec19142e18f5213841018e7d04062be45998c1713ae2f2c010834b004e1fe45ee86cd12620c8c1708ba10aae1dfa101c7a909c2080a136ce171ecd080e05b802104da1cbc2348b47009a0c8c1a6824d0d42014410183f288d31c8c5e382a1942a1ea20eec117183a077454f82a088bf0cf457b444595d60cf459243e58ade2082136c0b70e5e2ee45798b2d182e275c62d87f904da2f221dbc65b00bd07d61a681f51fc1031e9b4828e816f02dc0638be901e31c8c5ed40c781e21fe405b863b0ffa0f9420d80c706121c8c0ca4309ac1e2f52063c41b00421fe4963877f0ffa0d2c6be94dd061221242a8845d13ae316c4409093088a4d9c32183c3065e031c22f8b9f272e0eda22fd273023e13e400d445d8e761c8c3f38b77031202c21dbc9d913ae272c62d8881088a2e72184c0211afa0d2c9638853171e2f745ea8b33004e1544369895f12fa32044b089fb088a2e842b283b715f2037c0f283091f49111632c8a251a82209a220c099004102de01080b717d2471c52640b7804202dc8e383e7a28a224a05bc02101e21dfc3fe87f907ca10941f391c7083610fc05b8181070f1cf458140b782421bf45218ba117ba2d3458b865905de0b2c4b889fb1dd628943a08459112651943888dcd09ee516c3c0865d104e02dc1f583c50fea15d406f893f0956413c9d042cb85de196463a8d11123225ec7bf955905963f8c1b286db0dba14e43a984b30eb619cc1c3443f966610d639e8b0088371a8c01043e7971e2e0ca318a931f9a27f40818cfb0fce1cf419b8cb516110b868f186a081e303c41708322876f0cf40908af903d248342b242e1a28a1a82078c32301e23f7a105c659038228f466c83c300be38540c041b3974219645c7820b21b2308412e82bf0a0e06cc07f40f187ce0edc20d8b2d02420cf457982e101e1106e1db83e70e5e2ccc090833d15f21a84170c2e100410ede1f3841b0fce275c62d87f917962cb4010905d103e0f0c3fe8e15076d106e1f283e70e5e106a217cb250a9e2c9a20dcb8f24922ccc7d980210d42500420d44258aa23bf220dc7370d9a2c5c01c80d301be2be40f491fe87cf0f940108853075e1a847cd830f0686471c92d81e703d24e6c7ca80532a76577c43186b70d7635b423a84a087cb00841f28c0f07ce103e8e394ca87cf0f94607889287cb0c8c01091c70f510ede0c09306876b577c01043a3874600821cbd00109b625f21bcc5f30a52159c32286851bba06c4012846886d30da4372830c80431fdc010424f8be6083e324855113b2275c4f0836118ea25ec62d87151c5a00942b385e319b231a420a890c80431fe401084fc804b18144e4402196d61dfc127802500422d5c2a883790c9217cc1cb87e7000e2d8c107848916c227f47e0872b12ce39549fc8b04841f083c12082b4872f15446dd424f89fa2dac01280210efe093c5ab8b5d16be1a042a8871d0e6e2d843f38b05000e0e5c65089fd12ce1bac2b343978786469a127c77f072e093c3df8025004227644eb89e118ea25ec62d8e2d19b22d5c5ae8b6316be1a041b28c290d2a0d8412343a9977a3b245dd43978efe19241bcc02516b9093e3fc824e865b17cc2e58ca0864333a4515424f849e005218dc72317750b76a86827c849f00949a18b65049e27f467d87e70e7a001c1208b04849f00945b5905b16ba093c40e426d9b62093e324877e804b1fe400a87f90049037621a842f019e144a012cb6b004a09b43fe884f01ba2d84127872b0e522c145aa8d0d05c60b742a281f1185e1ef440b851f271239d206ec7fd109e008437a86f3049e0834146842d0efe01fc5ab8b6316762c842a882ef01ba2d647a98ae727a6037c88a40dd96421bcc216820d0cb203744b88eeb08b22ff46e68b05045a1d04458854516a903762a88c751a2225ec7bf856b1cca0d941c680dc84db09b40bb4307973a2bd4a5e8564859715442ff944284db09b48a2840e84db00943bf87fd00420b2c5ab8b6316be2c8459d807f16b2154436682ef0cb21cdc01c94e10e6a2c1406f845904da2d52165d5c905632d7c39b8b04850f34ac12687812bb20cd2140c78103e24f5a136cf0d15cd098e8338b2c849f09042784025804a116a0cacb4903022cba012c195004a451428b422197162cbc3d98af484134b1c6284195804a08240ca87f9002a01fc10794e329fe0b1c2268080841f0cdca8d8f3729fe37c4163807728cd06563fc801516d6)) (q (ReplayFast.packedGroup 6 0x153c8b989f927f90c3e3f883170bfa01f214fc16100290806021927d12f90586009816117262c9414f82010fce2764021892c861b201c5a3428b8fce275c4408c5b038218020b0c28b02c20c32145c28b061a007c09187bf2aee1fc41348243143e0c3a18bc7990fe23f0c388430f90f6276214fc29f00fd0c360f6828b8516007a14fc05902410a2e0098bcf04e604bc10ac351042909ce009884c842b471c20c420987de0cacabb88748403004c8f341798cca43ea0b0d57706ed057e0f68013025f1cd45bf40f38e6a2c8a010c3a101e5007e010801f09f904161e984cc803f03c4590807f0fce2764abb80b700860dac1bb87990e22304c71a847104a61edc022801f065d03c60f680b780262da2010c85b00420cac02c85b1005e1ce43cc81f107dd016642d82e706960a24404402f8026057a013d0fd05ed0086010957706ee1e6442d81f08043471c4168013804e004c20d8021002600bc31589c70026009c01783a30c5601644f3402f816e004c0108853005e07a41a68e87241621acaf6405b96061d0459e402f8026008401791e902c100be0138013004209cc3bf87f710a6205c4e38543005e0a2c0bc8854805f150c1d882150e8607841fe8f110bb5009e3fc8015002600bc013812f00b618c401095e900b20c3c7cd834306aa385c9cd8f9527d23de43d08f9e80b7004c1da802f88b6004c0178027004218ac429805906ee016c2dd92da805f1fe407887f9002a00bc3bf405ba22e0ddcab88545053d00be02c802f00b61cdc3fb8b1c80b700bc3fb8bd0805f004c02c8021005e07a41a6886b00120dda01cc34d003100be02c80c7005e2c4458a8b0116122b84366855101be26d401c402f805e1cdc5e4402f91be004c3fe8059018e014c39b8a37165a2e245a3855101be0bbc88b8377228a2e6c32c82cb12e23bac79d8459020a2884216856b00b6258c4b6892f274222141b286d9005e0c320f1c7210e720d3c29583ee817719243f389d718b633641964013816e082405b80bb00420ebc4288201016e008405d834303c6016488b801306ed0c3e0108343061e0ebc428805909ca101c17286a4802700841a1805904d20314aa4801284030dec40b41e380420ebc428923b122102ee01080b701761fe401140bb8ffa016405d87f71dcd02ee05b81e300420efc02c8121016e078c05d820100421ff43bf8425062e1bd410687f7081e2c7408c8b950be631ec3a08aff04d22e02207c1211e862d040488b3e862f08043fe80590fee0c5a100c0210ffa01645878b2b272a0cec3958bbb077e1bd43798b87041a10b43a08b7304d24bcc578896d110a381205dc7fd00b21fdc7738201016e00840f183bf0fee1ff402c80bb062f0c5c1b8d00316390c5e7a1821d96061cac5a44201804202dc0f183bf00b22c3c7fd80bb8042214402c88bf0dea0f5c08f8e9d045a02ec74380751e3e1d620f1c7fd08b61fdc02c804d1e95016601080b700b23a4442882e71e1e0d2c70b84071b022fea02cc0590fee12bc5e8821d06fd02463278c210fce116480c405988b6008405b821d040202dc10e87f900b2008440c82e710a2078c3bf8091178e2eec5c58b9d0be601f43128103153e4762048c6fd0ff202dc010881905ce214404840598042116c05b91c700b208064e094d2825f00841d7820080b3008405b87f9238e39a43bf834b0ffa116c0f18059062e2cbc5ce8b49245e155c9d08fb713ae04bc4374317a95239a440c83170e3a48d218bc6590aae1c745968fb7168d016601082e710a20ebc91d805883c7008405b82e70fee0dc43fc8e91081e0c5c0ee81e308810c5e010885109d9078e05b8371081e0084748885105ce3c3c76183bf2ae23c047f5831703c5103e0108851084d08263fc820886e300841b881dd081d0dc61b8821d016e1fdc20787f90883008417388511d962fec76191d9102e485416994c2881f1fe410e80b70042534c01143f397a20dfe38e8bda86e3008410e80b713821fe4a69801485c3117c59842c797021ca45ed428983c20f5c206421da38e0082104c0230041078e31390530eb103ce1e7840a81e3009c00a40b788b6009e3fb802681330d640f180f302a5009e04c80b7004e2fa42208a4c816f03c401380b7043903c60138be90042471c0784203889205a204ccfdf004f00841018099004e3e6c18782c7044607e61bf80e880cf10c434a8699048e019c3014149965606045a240278efe026410180b7004207e41048bbf16662e3c32485510be60a245ee834d004e3f045ea8e7d14861b7c4568149103a14145d04289816e08245df81f9171e17cc5998099040600843a4820f1f562c5c144840e841302dc10481f90132080c36f80b700421fe445682e10c9220744fe8a0112ce239c7168371238e01443248723171615442f983790d322e740e785b71bfd0dc64568649103a1cec36f8b6d0e4617cc5bb814902f50b868e3885c85130084a2880511ac21bcc27d844326d907e60fc828885b71cf41474289840607fe5fb889283f302641018bf722b2532a0c2c1850c0502663bf81f915f2080c01081ff01322c5c19f8f9b01a60d0c05b8bbf22ca26dc5c741ff8efe02dc0fc8bbf15f22ccc60b89e11a0e275c62d89d918ea0cf41018649119a328440e8cd9171e1fe45ee88ad0f1e2fdc58b804d16f6365c02f41f98efe) (q (ReplayFast.packedGroup 6 0x471c15f44018026525c107437fa27a2a4a15fc693041d04a60098128831b185c360818d001e1fc4a2d8e670af1083e15f820f06d202da15fd1c7041e0da4139420f8fce0dfc15f820f13b2010c25b960b16990ff60f68e610f3213ac374871087d7278471689d718b60efe2fb839e872f07b43cc8ffc86ff0afc8e380b6862f275c2ab86591fee1c5215fc2bf062e2f42015c88118b6155c01583eb14790c5e0098bcb179e1bf400f81ed0e920ddc61f831704022d7a18bc013173619642ab8bcf177217dc3f383610e2a275a15fc20f057e07b439b87e713b2010c18b42bf80262da400f8013109a1ea439b83770dc207b43bc8a13187e080458582bf161d0c5e4038b0285ff0bfc650420190b608042a28e288043079c01042bf940e1f9a015cc5b00561cc4549420f841e2c82150c5451c85083e59691c70e6e2c02100c5bb00124b6c0299571147e3adc0b8c2df0035012602481cc8057220462d8557147a2a4c0e08d5d057e03fa00fc013003e00ac2ec415f87560caa097c551072d03ce21e89d8805700ac5af801f02e200ae009802b003e54aa018c3371e660482015c01f064600ac00f80570062004c5e787e713b2010c1508b4680af471c09040318056007c3f389d90062010c3d4872f142a2d32018c013003e2f9c5f7876117c2471c40392968057004c70c801f841e00ac1d9802b0656015c1a7883100ae00ac1a7801f095e03cc2d5835f06b60cac100803103ba057a018c32b069e1b2c257835b06a60ce42d88031025d080600986cb084616ac30385910bc20f8c2a78439215e25444108cd90802017a02bc02b06560804009801f005612bc211805706bd03ce01580f309f9083e01584fc81e700ac07983ef06560fec01580f3065608061f7809510e903ce015801f01e60d7a0afcef100c21332079c3b30026108c195835b0b5603cc1a784af0e4216c436586070062057c1a981dd07c6153c37593fc82bf004c21185ab0c0e037c8b086f70722056a018c01306960b9c211860706b60cac3f082ef05e20bcc266815f25f6159ca2383530062014414c85ec82bf258c00e827c825f4584086c7f1002903ce1d98013095e108c02bc5ab0c0e0cac00a8c3f0fe20f8c03e83168057015c5c4802b0e6a2db202bc01f0056015c00380f3021a2cb2079c01f00ae001c01580f3021b048404a94d2817b2bc47788b44812b04340be805480af004c00f8057179e2ee404a8b2c80af00ac02b87ff02bd015e00f802b0fce1efc05e80570e6a181c3b48b8103da083c3f840bd802604bc015c01f0056001c05e8b25171204848e3931e817b004c015801f000e08045e7921f17722cb41bd8121067a0b9c8e38af3178e05bc1bf80bd17a10dfe5cd8bb9146e4884187c505103a1c1437f91728403004c00f802b000e0cdc1008121067a0b9c18787ff108a0f64a7a8e2b21ce2b2c8c4430f803e00ac00382010242471c14f837f0056007c00382010242471c19e830f03ba0ec638e8af4861f00ac00f8201000e04848e3830f06f61c7430382e7173a48bc2a786e3132227ec1cf437b8c0e0bf417d8d211ca90c3e38e8bba8403098c1de8b39040240ec8f180c68403004c5958b370c0e285c00380a7164e13fc4738737211e2c0408191c8805700ac5c48b5700262e4c59287e713b2010c59f8ea50e6e2c22015c013003e0dec0158bcf17720256648934b168d00ae04a815d003e02543f389d91a2231d41bd82010ef607b461f830f005633945ac430f80261f9c4ec8c75187e330c49e877b05e20bcc01892f88403004c5b48095803e0dec24380950f7e08043ff81ed053d080600987e713b2275c4f08c751986344462d8e2d053e1dec49e820125de1c745dd92e517b61de41b0843114de0c1406f88870d3d080600987e713b2330c49e877b18ea1f8417882f300621c749728566812b007c1bd8095016a1ffc3cf88451006154418783b1040232321d8c0130e6e3b0c58d430f80260bbc92b4095803e0dec3f389d918ea344418780950ef60ec4015c7dd0da200aa1d8c97d0aa20da63f881ec812b0c3c1b4801f0dfa0dec24391e300262f0c5f787e713ae220462d89d924624ae45d280950fb23364293897d1a92070420f80010d110da600f83b080571b3c0158368861f007c3f389d9198631d41bd87e105de0bc417983b1076a1dec49e80310ace15ac30381ed185a40ec0099225061e4c721dac013142a2d421d8c013076230fc41643b180261f9c426873710962c3c3e18b0a86f72cac3f38013166e0ef459c81ed0f862c9c61f826282c3216c0f4920b0ac9007e0b0832b003e0d3c1bd8830875f13f41d1c7f100450e861e684cc86f7058400f834f06560c1e39084fd138216c20cfc117153e15920b0c1611712007c98f4161803e534c009801f02c2067c5e78bc7146e1efc183812307421f9c4ec804310f60dea183c013179e2bcc18382d886f709f45a3430793b2010c5a38c7501be379c13e419f803e534c00f837b0246067c2c191170e3a0c1a0cfc37b0b92151400f91170e3a067a1d0c07f02424de47868135130e47c20cfc051033e40545b0437b82c2007c14f871d15ea037c60b89d918ea010c6f3827d16910a7e009871d17b10586131801f82c20ecc0b0801f053e40ec8dd8a7b107613f214fc013053e05841f184af06be0cac1878422865b) (ReplayFast.packedGroup 6 0x2d5c05b87e71642276466186071022275c62d89e11c5a10c41b08c7519a626b41b6864716c2201c5b192830da61e34a86810a809f013c3f389d919862c8405e94d9016d02f62558043167d0036077800d06da3a9405e87e713b2277c4eb8c751986269462d8881064204c45dd8b2b092e2e64a9c893d272235244039087177a1dc44e581d50a9650c409d41b798ea17f46cf887a826303bc0068ea5017a1f9c4ec8c750642278471689d718b6330c3df83cd100e09ac30387c310220a8c5938b9d173e0e2c1cc876f267e01ac39481cf03ed02f6474800d01de3a9410b8807177a421c519849716560ea440f81b70fce27644f08cc31a0e24f43b787710ab223440eb836d1de2549c05e8c2d0261085e3f389d718b6085c250880705b9085e17383ea8217272c2a6805f0aa6363415b8dac801b03bc027800d0fce023c0858b25096e1f0c593410b8fce275c4408c5b05de0acc250845f09da12ac84f881d0e163392047cb3f035e1f0c5a0404f9656125c1598b44801b03bc10886df009e003450b8b25096e2cbc58f8b310fce181c4ec89d719f613fc3b8876f1986316c329907b0cc23dd2006c10b0566128425587e713b2275c4f08d1118b6341c69e8ccd2b46023c2ad85750e52238c45b888b001a11a2085cb3f09b606bc50d8b4916961f9c1b086d313b2277c4eb869118ea330c4d28c5b0ca615344088f75127615c43238729057642944be404f85ce03bc02784b7060e1f9a027c7490f7e13dc159824f0955003612c8487009e0bbc2c1825902de12cc3d9827b1c0a0e34085800d042d13de3a487bf167e093e3f3824f0fe103be10880ef06b613dc02681048abb155426644f789fa12bc27b8555900e008a2a6cef5113d13de173834f0b56108c2668043132227ec27b83e3264a372c24887810faa148c83c87f089ef1334227c02305db353c176803685bb0b7425c42ff96ee1d0458940ef81de0dc4077804d05fe0f56250836f8e56109a17fc21117ee217c10e87e705c709f410fc9d718b619242fb82fe81df13dc59084f716d613dc05b80ef0fce275c62d89d9198613dc021821f18b6201c1ea421fa5562d14415821e84d712842768ec9097103be27b8b2109ee02dc10884f708aa09ac1598b3b0de611442248d611d020474171807b01de2ab2135c44f0b52407c1b788ed17f201ec534826b280913de27b8549965e08442a3cbf70fd513de27b821109421bcc22785378e5211a227bc2e704220ff429b880702ce1f9c4f08d0714ea4a4427b8bc517c62e9c2e3827c82cf35846a7936d01d60344379816708a2539229bc3cd0696353c93944f793ae316c1d483eb87d609f21fec2b3072f2d243948bf716790c1e1f587f083df210c1ec888f0f4a07ba108c307061a13f4108830d0656108c00f83970b62080439c83ee860f0844186832b069e1c7c18383ee87571f2c3604389879a07a41fa834d28910afe15f83cd060a11e49cc423b871242dc46b4211861a0ecc00041e3900e1242000c30d000213f200ec77b0ef23bd429c4001861a00741ad801f03a20cac1a7801504761c842d8871f07de0f8c2f084af0b56108c2c882ef008625c44fd8d3d1042336440e8533072a1c141a989ef0b26514c48380010422310a0e8c105238e013206dc76909210076186842306560eac186832b003e00741a7832b0846005461f81e307fa16c200ec4af0b561c7c39083ef0b6214cc00a8353003a0d6a01bc423008627ec41083c3273100763a487210b621c7c3df84230b221bb406d87f103a227bc4f4890718b600dc00e41d18846164406d84cd0ef21dec3df8ef5003a280471681d109ee0c16a938d7d279d07462c887bf08460c1483c408b81160744182869a803b106432485f70ef21dec69e8cd9060a00742c4898f270906a64c989fd1a7a33640d440db8ef21dec02180db13f6106469e8ccd0cc237442c4447d925e254c38a43fd85ce0ff2009c01308f9033600980cc8a53004cb1041478026051a293c01310151486009863e8953004c254451f8026460a28cc0130f81066600981988a2f004c4704069802601a2287c01321a1142e009937a8a0f004c43e450380261aba1e5c013079513ee00992b889f3004caa944f380265292278c01329f113be0098a0a89db004c91844e3802649d2270c0130bb1136e009930489af004c2eb44d380264b92268c013253113260099212898b004c52544b980262f8222bc01308ad115600984548847004c21144b780262cda259c01315f912ae0098b92894b004c5f344a180262f6224bc013178512260098bee88d3004c5bf445f80262e921e0c0130781116e0098bce884f004c58d41af80262d4200ec64918b6208449787790ef617dc035841912aa16240d78427003906a641083050352162220cc77b0f91036e1c882ef0c1a036c37b430d802610645e781ed191a004c20c8bcf165a010c18643eb8c920faa220c80325c1109e2ae85f70972179a20fc5f70039106e231813a88331c7420c8c8d041e2cbc021876907770eec5a442bf8b4e35f415f4419841e0a7a207c85b0f3a1f443e9853d02e10ede1db8a3c87db4de400483ed217a385c1728f10841f083c3ff8013152e103c3b9840f041e004c548440f881e314c107440f841e09cc0098be712462da2200ca1516810afe008859c841f083c200877316be))))) (q (q (q (ReplayFast.packedGroup 6 0x13c2d9935f022a1ab4361854305ce0b3c29040e583c2216c266842306b60e44177809f04222fdc02d835f07c617f44b5835300124de40c780cd0392072c1a680bf081206741e04049809202dc0248b2105662cec024c03900460034108804917b6122459c8b5302320e440f9848917b6027c2a28bf700b62e545d385fd12d62bfc39585c929762c72024c039004600340248a17096e2cbc58f8549164a02ec59387eb00b7078442d854500b502ee2a885fd27221f9c86c90af13b20e4c66040958b4e1842024c039001a008c02482b3094214dc15983068093078442d87bf035e286c02493cb167e151402d8b4100d7075c3f3405b8ce216bc3634049872e084201cc0390091013e1af842311a60d4a024c00d09fa103c00a40398072093c01c810b00b600e602485f100460034108854517ee00e403584b7009e103c05b404f835e0bbc244845f0cb212ac250804f09721724369832c80d7008c1088bf70072109424380490be21b7c0358b39165e2c7c5938b250cb24e4486c8cb918420f141e390af08c60b12035c039001a0844011813b17ee216c207804f26f203942ed4039801a0844011806b096e06bc05b8bf70956154417784a1081e12e44e589d9182e00e4259406b801a01ac5978b210e562704580406b85662cec5a482bb182e1cac5728b0306c60062024c04902160124127805b009302ec024800d04222fdc011840f0012013c59c8b2727b21c3a027c04f09122d4c57f88d31729013e212804f05de0acc26284a108be12cc25584e30972196406f86d322e607944ab8e3108ca0e3c1c6897f06ca1982027cb4126e21c3a024c00d004e2c8400682d3004f16bc2a2885b0d7e34d4008402384fa009c108804f001a13f41c18022804f09f401382990911009e027800d004e01245908b1f04220e0c59887e713b2275c63a8cc300b22c0479a888118b612dc3b88b27142e2c9421793911a9216140e086010cc240f2024c0491641009e006804f004e02dc006804f04f6009e0358027011b11a404a81f6804f216c2a280c502da006c0f0866b004e1b12035cc8d0212012410883830d1a1b7c63a8cc3135a010c05e8321127a2d2c9208b410ede1dc43f3806b0ab20a2c4eb89e112722344046879118b6341ca42881f103a0f0c15b864300b22c0c1cc8ae51896453c1b3439980b2216c9bc95092b820b942e24109991a08440218bf7167a01643a08b028093355c33288bf1c2e04240f0811f1d3a01221c1c29b22460fda0c7c545031d0d9e61d843b0db21d72027c27d009e0d8624484af05332ce41598b52809f013c1d7417d90b60b9c144840e809f013c127805b0215013e0be804f001a02ec14c830789421cac4e084268533216c2a28c8d18ea330c1838a17164a2cbc58f8b27085e1f9c2c289d718b622040e095a30c020a643b882f71662103c0f0866b0d890c1e3f382bb93820aea16ec85b0a8a103c37a81e10cd60f5c9ea82f70d8905f60be8b2102fa0b4e05b827b85662cea0bec00d02fa042c006817d049e00340be87f104f61f9c15dc9d90086087213dc2e7001a216c76191d905a60b448f88055121505f642d866526ea343417282f6809f013c27e827d02f906b63958729160d05f602780bb8fce2c8405b80bb13b1013e006821117ee05f41a783ef009e06b20bec21117ee05f4127c537094107ce3948b8082fb08445fb827d07fa042e3f58b2e80b71f9c4ec80432795013e173804b0c2e2fdc1a5804f03d2079c0f9404f90b6096c70b840c801b013c27e804f02160d7c02d85ab001a15542a884af0c92108c2fb835b0dfa1efc26685d5072244c44a889e90a061d2c23e410b809e084400684fd0216051e0ea802280b7013c27e83a3009f016c5ae805b001a1efc0a3817d016e1bf40274217942e21ec592417d80b62dac108800d17ee22640a3805b08aa19243f389d718b620743c089c30e21051e02d80b700b609f409dc7e713b22c8405dc0431675016e00682110f7e02ec595849714662f1409d8147009a2d140ea8bbd00b62e1c0be83671732075e0db89d882fb1f9c5c38551092e17f47fb8643117e3bc408f8758828f28cc24b8b2b0f7e051c5c380f38bfa15443f380f3193104ee05d849716561f9c4ec804304fa2d1205dc00d0276122425b81d7042e12ac8b280df096602ec0be8060842f04ec108800d17ee11a408581f78e82109a0ebc13b001a471c026827d035d051e08582108277003437e87bf00b604ec027c7e713b203fc63a8b95149e013c59c413b84fa016c09d804d001a1bf43df928909b61f9c4f0808f01fe38b40a388bf023e3a1c3ac405b82760844006889903aa0e0c02d40ff8bee27847168d0713ae316c67d86490082207466c836108620b5c07f869109fd016e108813b009a2fdc02d41d58536277437a413ba38e0032085cbf701290036006804d0216157427e410b801a0dc4006810b17761cac587410b801a0f54006804d0fce0b8c085413181be04be3958ae082170134581872b27fd03be5c580338e562c22006c0ef001a13f41af85550065013e466887a806716ac211860706b6084401984cc801b03bc10886df001a2f6c5ca8489178a293c27c8b3919221f9c8358b5313b231d466191bd10220a8c323804f17c621a40978e82809f1efc3a4852d09ce14042b3400d801a2d74077800d009e) (ReplayFast.packedGroup 6 0x84250872b084e0b9c1a5840700bb1034264819729c9008605a8803004207bc027821d00ba234c077405d825e2bd2027c865069a07a404295ce8097004400683d90ffe200c42283bd016a0f24419806b009e012c02e82ef094212ac25c84b3092e1b4c8b0406b908a0f6441981ef0cde032402d825e80bb0acc025c4db167e2b942a88e06804711bc77f4011801a1ffc00a8211001a0ef4008804b1006008c0d782ef00ba07bc5fb84270e8211a202ec0b508be155c25087ff09721b4c4be897117ee145a025c211001a0f643cf91a917ee1c44a3d94cc80470844006802303de00b65fb8027835a0bfa011c211001a0ef400880218ffe200c05a87e713b234440218709168a2d2c5a080138c8a171a008c3d9108a004404a80c880232fdc42283d91066200c1808012801b00b40108011004601ac00680270092012c1b58b6b09fa090c86c89d7078622040ab404b884a34ac1268bfd1d2a0cd422c8103050e1bbc2574049884a0f8c22f8b2715da2e0c015c5fd1c0d009e006806b002200b401080230246009c5b584fd0f7e090c4ec89d718b622040158aa908bd00ae0158216804f34ac5fe83511d2a3a8a006c06b005a008c3df800d164202dc013804a801b0084016806b06c200440118211001a012459082110f7e0754379842d09fa109402e87e7098a06bc22f84ab0972109c16589d8801b008c035800d0022085410885450926149a046c0bd164901ae035802104220034008885b00720f5c0f080592b82094c115406b84220034008802110b600e40f0805900d607541eb809f1d5255f489082e500f601be0b182070b9901ae00682110022008c1c185268097012c266405d804e2c9459385fd1971012e1ad835311a60d7a01cd571230e38d4388801b08f646043e8403390b607a41a6920b0066027c2564033aae255fa016c02d04220084008800d006600e402583e100ba0dacaa4832f0de61124022405d813e2fdc130404b805a0844008800d004200cc01c823f2ae2006c29e865704ee1bca01cc21100222fdc01080230072012669587a104c100e60ea852680672fdc2df8d4f0dea21fc9b6828d01d6077c8ea402d802208440108023001a01640ea837d0a4d00861088011004600340168033007201240258021009608440068011004600cc01c83e10f15012e108800d0022008c01680330072012433890fb009e012c6ba836b00ba047c198405d80960dac08f8253065e070c080807700ea114c049404f86b6013c266404b96d61f9c4eb8c5b1a561e04b11881e809319c404e903b0b66077c08a831f1ac21bd453d820502961c4c6f9819d07561b0a01ccd572ae2006ca2e947704220a9c3ea40338b4e18446ab9571003651c46bf8aab03aa149c019947528ee2aac38990a70dea1f5411682ad0d7208ea019cd57003651dcab881bf022100b61088011004600340168039006601241af835308460d6c46984cd0466051a024c00d00460044108803900b600b436f87bf0092285c25b8b23164a17f42a887e71932331c4ec89d7030e31d443d856710261c5c15180dd10e61b6c2964049807219c40f08d5700920f3c6ba811f1d3a05aa024c2110072016c3df802d011a009e15987e71436009c59f40339aae385c019403990b6355c037402d90b6355c03785a710b6078433886c30b3e42f437a81c727a9004601c83d3002200b40518b60805b00440118211164202dc5fb87bf0057287c0798b56804f018c4ec402186d6006608f8804802300e4006801117b6216c3958b1d00960b9c89083cd2629004601c8023001a08440088b2f0e522c8c0248026802300e4011800d0f7e0064008824f00421f9c4ec89d7110200ac02e802d1b4a288c0db8b6c805b28ac0318b828057093c119802a8043008c00c8011049e00e43df802d0fce2764010805d94762e2c0db8b9c8043093c01081ac805b008c00c8011049e00e4006821100ba00ae01687bf0fce27644eb89e11986341c73c9291100e06b45ce8b7717a600ac44f405d90b6012c40382e72242017431681e7273a01aa02ec04b00f6089c02e406b85ce012c42d801b29ca14f478893b2805b216c1c44011803200e4011800d00220f440168033049e08cc3df87e713b22784683929101de018e63a843d1bcd00ce33881e110b616cc08a935f0d8607342a181930a4100b633881e110b6169c16a86c32c4e55f2008c019049e006401c8023001a004401687e713b231d40198af51e122e2a019c0210fce276463a80330262379a016c85b03d204cc16f8d87273900863df8ea50bfa15443f38c9913b200b421e4011801a216c10885a70652008485e82e50022384435386bb24ba018c28e95688023216c0f48f3f268e102c00d801107e100862d3832910b629dc867857b00360f3c24182df028600846984019801a0c1c00682110072008c00c8049801a216c0f88807242900665fb87bf0032009c51d8b8b00d62e72013c019081e121c42d89c10fce275c62d828115261cac585401990b6009c024810900a60064072912107f25012084c0270b5e2fdc2a2885b094e432c239852100360b7c01040e590b64de40f493470021012601385af17ee216c02582e7202a14840f39519004100ce75280328073012427e8049099a108c1ad804312e20d3c25780390046003407283ef0522078442d8671012a)) (q (ReplayFast.packedGroup 6 0x1de43bd89e91dea007440881a905f6255a012c025165e1fac0068011004a2cbc0288b390e3a2cb45fb8b2716563a3425b8a17085e12c4222860709fe1ccc4738dcb0e0a162a028c7eb16721c745968b2b17ee121c5938e8d096e285c00683370f7e10bc59290af0c0e13fc395896711ce2c040398dd30b1e162c0d884df01a6040c3828f4f22e90096008800d067a01540128aed15e22bfc57a809f0c9e003419e8a0f09660144170932513fa27ec4738cc309523bd43b8876f0a9601ac038c55704f901ae7e0841b0b150146243864f001a0cf450784b30dbe1efc5fb844506f6181c2828cd9100e025442c402580aa1b7c0068121067a004400387bf0126009402882c702420cf40388ea510be093c1bd860700d628ec5ce8b77245e2f4c43b85050916372c3a5917280d7035c4fd806a80a3201c02a8025001a0044003833d0242024c42f809d0fe100960068011000e0cf4090805501260144012848917b62f145ca850b21062f8c1bd86d312ae24c44f7896310220c0c2b44025801a0044003805500a2048409a8237090e0cf404986df014613b422f8497094212ac13584e3097213ec4fe8a010da63f044b389a31c5a1c3417882fd05e6009423187f30ad5028e0068121000e04d402a801100a208dc243833d01260b9c3df80a31d4a09f4067899113f60324843821a81af033c13e40a380aa1b7c006833d00221efc0518a3b17762e745c5922f1692134c1bd850519b20252051c00d067a1efc05189a113f6035c5198b99168a2ef4a9c8b87215e1b4c7ba93a113d224f43b8876f0cc1035e69e80d72b4633342ba893f01ca193c992932b012903965cf8b830da6340c764841d12a1035e5a093251695028e0468043168a4c045a5924106f63f02028c121026a0914028833d01261efc051848917b62f145ca850b174e420c06b827d019e12d44b8899120ae427c26e810308b2148c07384a281af2e9c2448b530fe2010c4a884b512e21c0484f40a382420cf404986df014613b422f8497094213ec40384ab098a0b9c0d787f105de17cc2828a93073e1bfc7bf899081471d24243833d0242024c36f82e706761efc0518a3b17762e745c5922f06f6181c28287451b960e7c66c89a7131e26f46a487968147201c05140cf98ea0c8403140a382420b9c05182ef008626444fd87f10436032413a86ff0e0a2e645c3881b22e5032625a83be81471b7c50d8b41168a4c0459f84db06f6141455b8991073d023e4ec8043011e2d12049c16717ee019c1638071849e217c9e5804312e226444fd8ccd00d62e745bb922f17a6372c66c878f0aea22d4880848d1452061434e406b8e522dbc9928b7880cf2fdc0b382e70de6353c37a8d6108a24db4075822729ca2a7c149926b0f3a14340644055801a048419e8007003e534c29984b315ea0b644ec934b09510046008805509fa0d6c006833702c20d4c19c85b102fa005202ac011001a0cdc03f885b02c2031c173804b82fa0e0201bc9c1013d004600883d3002212bc2d580370096015432484230bee0d6c006835309fa0ce42d888590baa0e444f7850312ce000c46682ed06bd0156006833706b60d4c19c85b109fa0b9c07785ab084609f442c844f06be181c038820d04e209e41248055069202f42d2811f023a006c2638022809700dc008834f095e0d6c006804b09fa018609185ab08463bc426680612262010c12c83c5078e27ec1a08d3d0ae2243a025c4fd095e3bc402584cd0126018201bc0110b560d3c257835b001a007c195806706a60ce42d884fd0146192401b8831017a16a43f78c4d0b3a14ec0354037a73200dc1d040a386b600341a984fd067216c44188089817a16a42ce8d7d0691019e19b900d1ab2146c033868703963f72033d00d1ab2146c1a4804b0b8204e42d8404b822e3bc418884cc8023003404486df009600440338a17167212dc5958b2f15c6066432484ff0e52259c5918bf7088a069c2a88de70bc6159c09680d709b210543f9869908761b5c4c78933019e107a033c011001a012c04487bf067a2bfc57884b315ea283c32485f7014611140318729132227ec34c8cd900cd004600683370112012c063800705ce03bc0728b2f0a8e004402a83a7286a0d242ce859f023e49fa008c00d000e031c13e833705ce03bc05e8313002103be1229612802300441a485a481cb0034044804b04fa0cf457f8af115ea028c222800d067a12cc303837b141e21642548db913f627bc4f88d3d2b4633344b389b10aea1624612894f01ba1fc457b40dd8f1a1b4c82c8dad050616e2064c79d0fa902f623784731c2e4e62051c00d067a2fdc04fc72915d1012e00680071de2012c5978ee702de1faa025c00d000e3bc408b80110096048c044812102de024c42f809d849e1efc2fb809d17b62d245c584f122621924177855113d2158423e409d8bee4f2402189fb0e522e04ad19591012b010c4fd8991220a019e0d5806681270b9c08b83490b4a024c74b8e16812705bc08b83490b4a4e6423c94b08113098c006801f00960cf4042c3b115e501ae08f8686809700340038337011100460038a9f0622048458f400d80220ecc0064011802202dc008800d100609ec1de40218bee2e1a008c00d0ffe0054008800d108a0844010879f0e221bcc41f87d080430034008804b07b2200c42283bd0422) (ReplayFast.packedGroup 6 0x12c25284970dfa083c36f903b17ee117c3f384ab09f627644eb89e1012231d44408e2d09120de405a404b80960f640dd80b50006001c3ff88031c2a04843f389d91986010c95d85f71689013e8e380068097000c0278b3300960cdc003873d106d016602b8006809f001c02b804b809e000c3d38007041e1f9c4eb89e119f6316c7168059142e2cac59980a7164e393c66c87c3164a2fdc5918d2303561ddc0254059809e000c3f389d90086275c62d87a700b22efc5a28b9919ee09f402ec88118b6001c00185570415016600380030f4e013c10787e713b2010c02c821f11262fdc13e808e80b328546958401168a1e04781404f809e013402c81212706031a02cc7e713ae316c02c8003009e224a02cc007041e000c3d38d290f02207432184771b9a10a42d24051870e4c22027c003000e013c19b849d186604a2027c007086e083a025d0350ee900ce14f845a803b1cec2344007803a013c003804b165e0484019800300b2014422e4059809e435c01940558fe22f22025c04b0006013c40384ee80571544015404b8096000c420404f8e4600ca025c03300961cf43e6404b861a00cc0038723169213cc17794a103122fdc110403380062f540199610806b16fc0f48329085500ce0018b33000e00d419e8af9009600ca01ac00314862ccc3f389d900862d3401a8ea500c609f201ac00316661f9c4ec8043169a00d44018be8806b000c0278af90fce275c4408c5b16662764021830d17aa01545d0803500b20edc3ca870e80b3000c003861728e6532a02ac00316661f9c4ec8043169a0afc003404f80060c34003804b8312532a01bc663202d001e00e8037009606ec0038003100612a44ec80b08097012c01b81bb000e013c437805193b21d8c02183ba809f00dc02580030ec61ffc06a404b806e02d40018bbf0bee1f9c4ec8cc3088100de0018bf5006e012c00187a7009e29cc0a4404f806e012c003804d00061e9c161819505c621ba025c003061100de001800700ca000c3d380370096000c3f389d718b60acc391922f2b562d22025c0030f4e00dc18d8037061a001c391886f0566087c0088b48806f001c0018bbf15f2305c159821f241d00461e68305273219dc263847900463ec40ac4007800e000c00884a505861282008c0030022200c42e8007002206ec09083d9016a0d341e487e713b2275c02188812bde2d02008c007000600440908bf48023000c3d3801100063bc43f389d718b6001c01b82c3245e56aa01bc0030fce275c62d8a852b55004600187a7000e4c2439193fe800f001c40c80b50376012c40180030022000c191803729ce17dc36f800317ee420c4248867008638e44a88971132227bc4b3832500a1012e1ec83631fb9001e0018bf500062174027804b1de200cc00380030f4e532c1b686df00062fdc752860706f6015451d8bd5173a48bc282899524ce40d466c8dd300be0c0c0d58e2680ab181c001872314862a141878ba080a3066c5d0404f80061462025c03300061e9c091804b006e2fdca73884910ce181c0218db912e226444fd89ef086233349338967078a30943fa8625211e1c8c5d0404b83ba00de00194ca8067000c191400780061e9c01988ad000e3bc43f389d718b609ac99b8a850ec62ef47818b9e800f000c00380108067000c3d3801d100e001a00ec00300231284006c7230949001e00194cb0a66077404787e6800700340018007003a003403f8007800e000c0068059051e0044012d36903fa0d6a008c0030066001e001800d0022001c00ec6b50f320052008c011076600440e880028023000c00691c702422cac0c8800d0006471c09080c7066e013458f84ad223645bc3d0813c8007003400187ff002201fc00a40118022000c1de800d03de013c147812103f9004600680030ffe004400380148023004400680030ffe0ef400e8121002900760068337108a0f6440182e700ba53d2008c0030ffe03c400187ff002a000c00687ff077a0cf40908009281212ca004c2e7108a0f2443283dd1e221a0a001c00d066e000c00e835b00120d4c19c85b109fa0b9c42d804a8013007427e8011003a0f8c00683370006343c0048a7b004a0d3c1f784af002a0d7c1ad803712e205543f840378b22108c3df8043036e056a012c85b03d2482c2df83f50462054c00d80f50a7a54649ad4009801a0cdc0018025003a00542e4800917ee07a420782dd022603340a68ea9270d0096001801d003e0cac01283fb07dd0076001801d165e00dc006807f018e1ca44e08b22806f003403f801d165e000c0068d0f0e560a3a012c85b07d90076001800d067a048403f8d0f15ea003419e812100fe343c01b400380220034012835b00060d4c19c85b109fa0b9c1a78423003a010c2ae401d87c616ac2578423132227ec992849101921fc2001c02509fa007400880250bc20f8c1a784af06b6003400183ef00a21cb41474051869e005423081230b56108c033835f0a9e181c1ed88072a6e42bc18180e1099a0f1c1e286031c4d000e00e8011004a17842d5834f095e0d6c211800d00a201342668bf706be181c4038491000613a417d8de880a3121c36f81230f7e09641a08915132e1d1a00ec011004a0d3c19588310bc20f8c27e84870656007c2d584af06b61644211800d0a66013426686cb0f7e09f42fb8557083e))) (q (q (ReplayFast.packedGroup 6 0x1e0038b5f02ba001e0038323222e534c6be805b031500ae173802380020d5442d8343051207b43ce87d6800f00cc88b8177000235f419194d305ce02f402383f30fce2784683929119f6534c19180070062008c0f683490b4a047c01540318fce278471689d718b627646618c7513c61c745a48bbb17161dec303907b199a10c43bc85390a261bac37686e10b120e542b3881f0fc21aac15c82bd114100ae3ce8ebb0035001e88b8001000e169caca8611068a0c8ca6980af0a8a197c11287ef003639cc10c8096804b1c7422d4007800e445a011c00317a22ee400bc5f7055d004607f8bba800f534c0bb80010b52026c05e8089089631342ce811f0d0e144424f400385f2000600084fd00022c8400080b7000201fc186800700062d9439d8b5517ee2d5c39e8b05002234ac5fe91e304ce11645ac8ae70a9e1bbc3d9810325563a546d4401180020bbc59d8807000600049474007800e000427e400780022034000800316c9000600180070002004400b8023228616c415580248047001c0018017238e015a00bc003000e108c0158007069e000c2478295000e008c1a9835b006201741af8003091e12bc00b86df090e04141a783e30a9e42bc3c3859108460bbc021888312e227ec30781c1103e100c33989ef126a259c31b93c5189500c600383d3000e000c011835300220d6c21184cd009a0e441af80df1302013a011c007069e008c1f780030e4a123a011c01103d2001c1a78003091e12bc3c38017084606242e98ef108560f8c01a838b22420d7c95b8011000e000c00b84230062046a008c0070006008c00b80010022001c2d58003066e123c1ad84af08ae012c1f180590b62174c01283cd223634bc256913504a6040c9b6806d08f6073c0a0813f1d5e0fbc29780710709012e00380170022000c00084370b620144012404988f64db2011c7ff09ad004600880070846000c0154011800e0d3c2d58003091e108c25784e10f0e1dcc024835f00220f8c2f0804b1b950046003804906be000c24784af0f0e00041ad802300220a52011c5ab0846181c03086490aa238041a94011800e16ac211804906be181c001848f095e1e1c000833706b6164400884cd0ba617541778043072207744f789f1132227ec706835312ce26c4810914b1a7a0f0c3398c250aea49cc4a7802301ba132c24840118002001c7788025002216c2024c003000e01242474001800e108c00180010057123c3b187ff0921001600284228003001c0158063002e00040018007095e0d6c21185d3099a010c4fd843706fe0f8a031c0070006013e3f884d6802f001c211800302bd00163b9832a8003000c00384af091e0d6c211805d06be00040028017099900c630c81c4800b0f8c1a7859108460bbc021839113f600dc8a58cf7080627bc483863706161b5436b80d900090006018800700ba0d7c001800106b6108c2e984cd033e0d4c06f804f0bfa1fc408d4035800600d202ec0070006123c1a7804909c101362d3800700061384257848f069e1e1c1ad84230ba613345fb804313f6207440f819f0696190c1e1859d24e611e422488fd0af9012e1f184230c0e000c257848f06b60134243817a8003000c0038057000e16ac000804b095e0d6c21b83e300b3108c50a8d2b099a1e04054404b8006001c02580578062174a028cef10ba5012e00384af0006123c1a7878700021b7c2d5835b0846012c1f185e10e4a372c1f7804d17ee0d7a026c6070825012e003834f000216ac257835b0846012c1af8607009a0d4c06f804f099a00444668551083e258a027c2ef27cd01360038003091e0d3c0ee82948097001c1a78003091e0004024cbf7052900c6003802b8846000c24780178ec6078a003c007002e06ec0188007000600ac25291c700bd00ae00b88030ffe02d40158c8d0006330c04685fd257500ae003820f00062fdc0278892803f017c25240178006005c252804f00bd005e00b8003003e2ccc02782da803f016400b401d878e030200bc003009e40bc0278003087e005c003820f003e00ac00e8bf7009210943f389d719fa017200ec04f0006224a00bc04f000610fc0278003205e0144001804f009a00740f4801f00ae1f9c4ec89d71986316c3bb804b08560e2c7198807002d012e00187e713b2330c73c89d718b6060494a8a1b0cb233640254057800e018c1074051809a00740f4804f000e083c00f800317424fdc32c834d1a5e12b4215911b02064484129825d26da2e3c23d8c92809b013c001843f009e000c015902e8097000c94a92b324820a2a015c003009e060413e8050803f000c00e800700560cdc00f8121018e0134430401f800e007421b801f03b6092a015c007041e10dc0258435000e0074107804d009610dc02b806500ce00ac39e8b0880cf10dc39e8ae080cb001c107843700c7000c0ff4057800e00741078437000605e4449404d886e40ec356404b800e083c21b800316664fdc7788af904fa00ac0ff8b8e803b000c02584a5092e12dc003805709660cf460b820f13b231d402680b5119a12ac5fb801c809b000c0258497096e015c2598c1713ae220462d8007094a1e9c81a806308be13b466c83e509a201341db827c80c7000c02584a5096e015c2598007067a083c21b805f8e7a109a02bc04b0006129400e804b096e001c02b80070006) (ReplayFast.packedGroup 6 0x4c04e809996ca1cf45824013800e004c04ac0030171004e0008343014607b40008095068602643f389e11a0e4a443f8801301471044379401380221f9c67d8749000e1bf40518165002606cc5f440a38f4e005c6034099800e471c0088bf70f510256000800706b23a1c136809500aa07b204ac0a10f6e001a009cdbd0ee614245e84011800e004c1cd8010812737c40004011800202540098545000e451404e80110126014c3f389d918ea02642498df11d5209bc0f580c500f6133c04f842507961bcc216856716ad027e17b866b02e9026604a8007002607b404e85450f3240e471a8e610542503a049c001000e004c2a285c9068e07acaa481df02260534074847114fe10ca008c09d0b76024c04c8053147e149c2dd85450c2e0634008866b1afd0276ae48000813300042a285bb2b42304c1298011012e42f49f28e60812700045fb82150125006e0008df11d5201ec30e80011be23aa403d81e7228a216c04c809d04b655c400d82df1d69027642d81e10cd61c0a04cc9c1040102560098007011a00e6000885b0686451401c8ea90f8d004e00180070172004a014c0010f3e0d0c6328029226e0724ae59592802700040098455000e025404c87e713b2275c63a8c5b013a48e412086f31be210b49db9225092a3e4c969409d8f3255dc81c8e350fa61f441748541054a4afa04cc01308aa001c23b8c3f24722ff48248332812b004c22a800717ee07b40008799182640e412984710fa2025c24c84950af9024e07b83472a922792009c007002600c404691c700ad02360f6808980020d0caa49039018a07ac2388043808a218a018c4770002355c2af4013800e00045fb800d22ce15040f6879907fd00360008269068655245fb95c92486031411782a90809001e0068007002639b400994cb0112023402180310026001c047c001108e0d0c1ec8deb18ca013406580ed204623746ca828904522a6c226908101420b442429129106902260098031000e00040f48359108e0f640658d948087004c0218088809f0004423804d11ba01e40574043811a00c40098007108e01340304031801a004c0038e6d0026532c000808d000e02d402187e713b2275c63a8cc3110200c40278b868063330c63a8001016a0d0c6f58c6501da040c018404380262174009808d000e000405a8c650482040c02187e713ae220468d87ff0a3d02360098322801b1284009800c811339b4003407f8bfa01de2a890c0809700041ac89b6806300041428d1b071600c45c140138026012c05b40758ffe1202025c001000e08d400984a1000e14dc01980010482012c02dcbf700ad004e009805b287101b6421806d0082009a02dc04100b501ce00083472562119c07b82230a1e3e7c2bf844926d901b61668000802700040038235000e1ffc05a80130e5628ec5e98bbb00da1f9a009c00100b6090400387ff016a2c3c5098b150fce004c0258b0a80db004c0258b9c80b7314c003404b800221141ec8deb18ca094408f82c1158500d6000872b0e4653a2003c03516c21cac01a8007160a01061208000806b001c01a8001094209041b74035800200d4003824106e100d6020805b009600d4003805d0fce276463a806d0a122f545d080bb171d017620b800080830004020805b000e01740f383ad20961f9c4eb8c5b0fe2000403a834326ce0f0cafe917109c9017600080070096016c02088dd299614fc226861909ea12f42608485020e3124000404180b6012c3f389d713c233ec62d8d0700ba086c325804105ae005a02ec04b0fce275c62d805b0fe2060a02dc04b000e016c000805d048201ac0134071800201dc03a81e7075a08f2036c321144d01ae00083550686090402a805300ce01dc1d690a12c3a110c70b846d0945019e3da800080cb000442d834306aa3c9446e84510c5223dc2bf84f5012e12ec37c8e170632102420381e102e1017600082410fce27644eb8cfb18ea316c44082750436206c01680010482015c21294c925da334c00b405b8002001c120804b004e019402e805a80cb0004003824100a3009c028805680c70184000861703ce0eb407c81a10afe375c1014061ab2e000202ec00110b60d0c03b81e70c3a587412d8e1680b70004120805500a61fc41aa885b11ba34340f88619089a0b7c0a884f50a2a1ef202cc0010686353404c88dd0de6111c0a7405780aa12c40298145053a000202ac1370001014600083431e4a2374228861f17ee17ea025c001000e09040258026809f38cc1c58030809b00041a18075075a4e9482595d0809700041a182411a9a3b1c4ba40438166000200bc003002d00de000824106863c9446e845111ee353c4ba4035800e00045a4872b04822c0a018d52d1f59001e0038b5f02ba001e0038032802300042dd80aa800f001c0088bc717a22d1c5cd8a3700622e243f380bb0a9e27644eb8cc318b63e8cad1828b0ee20152018c001000e00445e88bc706d21ca45ba80310b760c8c3ab91168063000c5cd8659146e2ee42fb87e719f613fa008c0010686001c018871d14762f6c5ce801117161f9c9c887c30a9e27644eb8bbb1986316c67e877b1f4600dc330828b08064364410881f0f222f543218bd310b60d540bf86c503c2126a008c00106863c9401a91170ff6534c04d8079015e00443f340358ed23df2018c71d1691)) (q (ReplayFast.packedGroup 6 0x2d45b08f9f0e56040c68d8b0e8037168c000401180060024007800b001a02e4039400f80020904005c0070022002c004800d0ffe4d0a005c00b001a58cca69400b8002003488480748013000400680090016007c00d8235001e224c027808e8037007c0068009000e002c19b802100360094449401b8002000c0038337001a0024005801f004202d400d80310bee37ac02880ed084a008c4b88c750ace10b405c8080804b2fdc00f40238002001c004800b006200346328103016a346c400833f161500860008deb108a306c01086790052095a010c9b70001002e004800b112600040068e8718ca001c19b8021226e45ec07d40218016007c004803480170004004800d0016007c010805500b2009a010c04b003d0046008800c803f0034004800700231ffc034400980020034003833718ca002400f89730021007e0008007066e3c940308011801a002400082131e910026000800d2286011ca6581ef00110036008801f001a026200fc0010482003428380118002003400383370022008c012801f0042006c01c86790092014401f8057112600f402986590bfa2654567405380021fc4a16865d00b6014c70b8863226a07ea02dc3df0001015e008803f009200341f3405196120cfc575404980020034008802508ae013446e8ea91125007e008800d003e00940248011001a001c19b803f04da014444980538a6a11d4226810680a3001c19b803f04da0284743802500220034028805311261cf43db91ae80a701245df8ba1021e224c6c08475287d014681d88928093021c000403f804a00440068035807e00d48cb403f806a2f5201ccaf9067e2c5a012c00d00221ea2011c011001a224c5fb8011000e008c006801b24a20cfc2c34023801a0044449800101ee170c91d9167089615f2008c09d001a532c000803f064600360008011000e0cdc006951b29fe009401180931a9a00e453d80491ece029419381df0d1602fc0fc807a809300046a687a121da1c44024832e807300046a685450b9207ac53f81df022603a40a640258022001c00683372a36115401180930156000419b86f5012653fc7549547018a07ac04182551ece044c0de831905d2543c0a64023800e003419b80112a360ac2006c0010022001c19b800d10b60d540588023004a024c01c807100f631dc3e885e90f4202f4ab840238022001c19b800d0162471c032809700d100360088023238e00340128057015a149c06040258022471c01284270e6e116a012c011238e02341bb400d8002001c19b8f25001a226446e400d8022471c00683768047004400383370161006e213833f096500460089439000206e4008c001000e0044250801b09660cfc21382410049006e00884a10a6e01540008047222d004600d802700360044035911680432c7419f8afe8037000412082e70046004600d8011222e016c0134011800209041f980010006006c010824100a2001ca7884b50bee00440ec84ff2a4602144b388e7144a049c6f3945e8023000404d801b0042090425a94d30a8207b400085f705ce004470b87d50f02086c6f48a01071638b44a388a480a3000402394d28043008400d805106d1010e52a82708037000400383370036445c01b80430cf225d47638026808701540134031961e0cfc578401b8002090400d94d2804300041208368803700046be801304820b9c00881ec802700049e78862802314ec3cd87d4801f450c03b4007801e0254003400f8002004c0078011094a090402f4013801e0044252872f08b500460038013015a149c00380130022003c24480b70126018c25580b308be024424b82f7014d004600780b70026001c0088001026e006c0208bf70062015a009c00f016e003c00391c704e50036000834304d214ac006823900a6459c0f580c5240a010a008c0890a4d003e00380950022004c0548007002602b429380010026004405180071a9a02b4049802104821bcc95080ab01260bdc37a86f3051a19ac04f800f00f6111c29440ab88aa577448040a3800200440518007002602ac0568526815702ac3f88021251d02ae00080070026004404980ad113201ec07c86230afe11246a6816901a22504007947b2aa20724a4440a987720002010c00100220084051c3b9002501de0008847015500860008007002635340548007002602bc01487bf0dfa1f9c4ec8c75018e008403b80a2818f004405780070182004a054c85b1eae078405440bb862e2e0a054c001068602eca9040a7814e02a2060c00101260d0c1b980010de64a846a68059016602ec7d680fd001e51ec34180bd8392218a05dc0010de6459c6c0844707fe1e840219570816700041a180b19aae092a02cc0010686010453d805904da355c2da40af8002105c0094063800222648b3809300f603e46eb80630c4615fc18e857b08920d640b483e901a2355c2cc855e815b024cabd829a8027004c0f640ab86860f646f582eb1ded02a6000834306aa17a433586672465029e000866510b60d0c1aa86c503c255c405381732c3a12f47a340a7a37202b2009c013014e3782009c01100260dda053c0110d42001c00883770f320b9c7fe84eb0faa1ba481c409780020d0c792879910b61b9c1aa8239259609fc940829300f6025c261875e81472e5407f8b86804317f40104013aaee001a008c0070022) (q (ReplayFast.packedGroup 5 0x30c6668264801b000c004800706be154426685ab0c9217dc19586cb06a6003400b8de912ae0dd414b40238b6e07d2010c003000e00241958c29003f259c00b40138026006600185b1069e000c390832a801b000c0048007099a19242fb832b0f261e543bd8779001a006441089fb1402330c71685250509006600480070cc20e4c0e98e26801b000c003800906561dec3bc801913f628046618e2d20f6022c0064019800e00243bc877b199a208412383950cc227cc0e991028027000c195800b00360d3c00184cd0f7e004c01f84d50031006e00180db000d00660018007001212bc2d586490bee0cac36583e30aae005c85788e712ae3ba40618d9b05ea118c2ca85df12b219cc298886d194a1372009c03f00f2006c1738d7d00261e6c25f875f1472010a008c0030219003e00180148017000c003832b0fe2036a004c0030b21001e2118003800e02dc0048007000600a4213874108d22fdc00f40098006008c003836d076a09ca003c007005a002c007801129fe1f9c4ec8c7500fe0022008c00b0042007a007c00f004200b401d400f8016008c04987bf0042001c01686fd0006007c007827d29fe200c3f389d918ea00947ff8011003200cc3798277085a068c85480ba806700841e54011804a002c010801f0006200c0168010804b002c0118021003e000c00780931d5207ac062803900f60f8403740218006002c44c8039004a00840138034805b0274011c02d28720104011402d804600b400f4025804a0182016c023008200b2011c00b0065006604988bf07c2047c00c867100620cd46ba852911d6008c2e6403597ee010415a401f8006007c0038027006a000401e80e31a5d003e020879909261bcc41f8710801b10642c44007801a001c00780990082003cb058002801f000c401800e80033eb4000404790c6000201fc09b000100f633c800080730e94000403599960002018cd4d000100a67568000804f0d0c000402581f20002011c3150001008618e8000803f0e74000401b86ae0002008c0930155003e00d8003002201040038027001e0044020801b0126007a007c0010dea003c146401f800e02aa00dc01100060004754812a8023001c00580b6801f0f84a56400d816e001e000800706b2000c61e839d063a11ac0fc4007800e09cc005d34b0005002613e8002800f00040018047142a534a001c0070012000c00794fe800700240018b65001a392c05b40038006003c006800b0172009a005c001000e00240088b57001602dc00680b5066e3aa46a68df101060e2c71989ef11ce007c036801a803f0314092401b800e00240078011066e0034005801b16b2) (ReplayFast.packedGroup 4 0x3c4038011012a000c27e8003001a0044000800b07de12bc009835f002a0f8c2a781a50fe200143c087ab1f9a040c0234005800600541f187f106be1334008800d000e00242fe854f000a359c388801d08b2100c7718eea802b0044013824b0f5611fc0da401380ba0012005c003000e0044257800517ee1fc40b2835f0aa217f41f184fd0062002c3c090d280170044388918708ea11c402280468003002c00184af08ae004c27e800b0006001c00683ef0b56001402687f10bee192400a835f0aa21fb421089930716259c6158000802b018400240138016000c22b84fd001600140268066800b003400180048023002c0068003069e138402082c2801b002c001848e8017000c00a800b0592000c27e8003001600bc04482088017000c1d9800309fa000c00580410b620d3c1ae800b002200340358003095e000c00380090b560d7c2fe86f3085a007c854400d800613f4001800b17ee0044257834f00260194001800700120f8c32c855707de16ac0068d9a802700dc005c00309fa0064005802b000d002e001832b0036201c005400d91ce005a005c003000e0024195800b0b5617dc2578649069e1b2c3df84cd00260d7c2a8802107de0034091802307c610e403e90af211e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h32 h44 h52 h54 h58 h59 h64 h91 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u116 := (R u52 Z2647 52)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 (R u121 Z3143 121) 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3885,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1631,Z2337⟩,⟨⟨(R u7 Z287 7),Z3335,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z3965,Z1019,Z1019⟩,Z1794,Z2429⟩,⟨⟨Z473,Z3550,Z473,Z473⟩,⟨Z1275,Z4032,Z1275,Z1275⟩,(R u7 Z1971 7),(R u52 Z2597 52)⟩,⟨⟨(R u6 Z644 6),Z3739,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1451 u61 61),Z4112,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2169 u122 122),Z2806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,(R Z3914 u32 32),Z878,Z878⟩,(R u1 Z1659 1),Z2361⟩,⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3981,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1847,Z2462⟩,⟨⟨Z522,Z3596,Z522,Z522⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4050 u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2005,(R u52 Z2651 52)⟩,⟨⟨Z682,Z3786,Z682,Z682⟩,⟨Z1510,Z4128,Z1510,Z1510⟩,(R (R Z2220 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3297,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z924 u27 27),Z3930,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1721,Z2381⟩,⟨⟨(R u1 Z379 1),Z3437,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z3999,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,Z2483⟩,⟨⟨Z560,Z3651,Z560,Z560⟩,⟨(R (R Z1400 u27 27) u32 32),Z4080,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2049,(R u52 Z2667 52)⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1532,Z4144,Z1532,Z1532⟩,Z2263,(R u54 (R u52 Z2860 52) 54)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3314,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z3947,Z972,Z972⟩,Z1754,Z2399⟩,⟨⟨Z440,Z3491,Z440,Z440⟩,⟨Z1200,Z4015,Z1200,Z1200⟩,(R u6 Z1920 6),(R u54 (R u52 Z2542 52) 54)⟩,⟨⟨Z607,Z3701,Z607,Z607⟩,⟨Z1417,(R Z4096 u32 32),Z1417,Z1417⟩,Z2086,(R u54 Z2754 54)⟩,⟨⟨Z775,Z3863,Z775,Z775⟩,⟨(R u91 Z1572 91),Z4160,(R u91 Z1572 91),(R u91 Z1572 91)⟩,Z2285,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u125 (R u121 Z3150 121) 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1636,Z2342⟩,⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z3969,Z1031,Z1031⟩,Z1800,Z2433⟩,⟨⟨(R Z495 u27 27),Z3568,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1291 u58 58),Z4037,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1978 7),(R u52 Z2604 52)⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1475 u89 89),Z4116,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2188,Z2814⟩⟩,⟨⟨⟨Z35,(R u125 Z3239 125),Z35,Z35⟩,⟨Z886,Z3918,Z886,Z886⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3412,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z3987,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1851 u116 116),Z2466⟩,⟨⟨Z532,Z3610,Z532,Z532⟩,⟨(R u91 Z1356 91),Z4054,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2019,(R u52 Z2655 52)⟩,⟨⟨(R u7 Z694 7),Z3797,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1514,Z4132,Z1514,Z1514⟩,Z2251,Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3301,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z929 91),Z3934,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1727,Z2385⟩,⟨⟨Z391,Z3445,Z391,Z391⟩,⟨(R u71 Z1148 71),Z4003,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,Z2487⟩,⟨⟨Z574,Z3656,Z574,Z574⟩,⟨(R u91 Z1405 91),Z4084,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2060,Z2700⟩,⟨⟨(R u71 Z730 71),Z3833,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1555 u27 27) u32 32),Z4148,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,Z2267,(R u54 (R u52 Z2871 52) 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,(R Z3953 u32 32),Z988,Z988⟩,Z1769,Z2411⟩,⟨⟨Z450,Z3501,Z450,Z450⟩,⟨Z1210,Z4020,Z1210,Z1210⟩,(R u54 (R u6 Z1925 6) 54),Z2551⟩,⟨⟨Z613,Z3712,Z613,Z613⟩,⟨Z1421,(R Z4100 u32 32),Z1421,Z1421⟩,(R (R Z2140 u44 44) u58 58),(R u54 Z2758 54)⟩,⟨⟨Z784,Z3873,Z784,Z784⟩,⟨Z1584,Z4164,Z1584,Z1584⟩,(R Z2301 u61 61),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3904,Z854,Z854⟩,Z1640,Z2348⟩,⟨⟨(R u71 Z301 71),Z3373,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3973,Z1048,Z1048⟩,Z1812,Z2444⟩,⟨⟨Z504,Z3582,Z504,Z504⟩,⟨(R Z1295 u58 58),Z4041,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3759,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1488,Z4120,Z1488,Z1488⟩,(R (R Z2194 u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3252 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z3922,Z895,Z895⟩,Z1698,Z2371⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3422,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3991,Z1110,Z1110⟩,Z1863,Z2470⟩,⟨⟨(R Z550 u44 44),Z3625,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4058,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,Z2034,(R u52 Z2659 52)⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1522,Z4136,Z1522,Z1522⟩,Z2255,Z2850⟩⟩,⟨⟨⟨Z187,Z3305,Z187,Z187⟩,⟨Z937,Z3938,Z937,Z937⟩,Z1736,Z2389⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3472,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4007,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1902 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z578,Z3665,Z578,Z578⟩,⟨(R u91 Z1409 91),Z4088,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u57 Z2070 57),(R u54 Z2706 54)⟩,⟨⟨Z746,Z3840,Z746,Z746⟩,⟨Z1563,Z4152,Z1563,Z1563⟩,Z2271,(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3322,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z999 u116 116),Z3957,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1775,Z2415⟩,⟨⟨Z457,Z3512,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4024,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1946 70),(R u54 Z2560 54)⟩,⟨⟨(R Z628 u69 69),Z3718,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1430,Z4104,Z1430,Z1430⟩,Z2154,(R u54 Z2762 54)⟩,⟨⟨Z790,Z3877,Z790,Z790⟩,Z1619,Z2329,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3908,Z872,Z872⟩,(R u1 Z1650 1),Z2357⟩,⟨⟨(R u71 Z309 71),Z3380,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,Z1830,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3591,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1312,Z4045,Z1312,Z1312⟩,(R u71 Z2000 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3767,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1500,Z4124,Z1500,Z1500⟩,Z2205,Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3292,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z899,Z3926,Z899,Z899⟩,Z1710,Z2377⟩,⟨⟨(R u1 Z370 1),Z3428,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z3995,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1875 u5 5),Z2475⟩,⟨⟨Z554,Z3641,Z554,Z554⟩,⟨Z1389,Z4062,Z1389,Z1389⟩,Z2042,(R u52 Z2663 52)⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1528,Z4140,Z1528,Z1528⟩,Z2259,Z2856⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3309,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3943,Z951,Z951⟩,Z1746,Z2394⟩,⟨⟨Z431,Z3483,Z431,Z431⟩,⟨Z1193,Z4011,Z1193,Z1193⟩,(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,⟨Z1413,(R Z4092 u32 32),Z1413,Z1413⟩,(R u57 Z2078 57),Z2713⟩,⟨⟨Z766,Z3859,Z766,Z766⟩,⟨(R u91 Z1567 91),Z4156,(R u91 Z1567 91),(R u91 Z1567 91)⟩,Z2275,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1003 u116 116),Z3961,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1783,Z2420⟩,⟨⟨Z466,Z3521,Z466,Z466⟩,⟨Z1269,Z4028,Z1269,Z1269⟩,(R u7 Z1962 7),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3724,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1440,Z4108,Z1440,Z1440⟩,(R (R Z2164 u105 105) u122 122),(R u54 Z2770 54)⟩,⟨⟨(R u1 Z802 1),Z3881,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1624,Z2333,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 (R u121 Z3144 121) 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z3886,Z814,Z814⟩,Z1633,Z2339⟩,⟨⟨(R u7 Z292 7),Z3337,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z3966,Z1022,Z1022⟩,Z1795,Z2430⟩,⟨⟨Z474,Z3563,Z474,Z474⟩,⟨Z1281,Z4034,Z1281,Z1281⟩,(R u7 Z1974 7),(R u52 Z2598 52)⟩,⟨⟨(R u6 Z647 6),Z3741,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1452 u61 61),Z4113,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2170,Z2807⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3235 u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3915,Z880,Z880⟩,Z1661,Z2362⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3388,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3982,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1848 u116 116),Z2463⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,⟨(R Z1321 u122 122),Z4051,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,(R u52 Z2652 52)⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,⟨Z1511,Z4129,Z1511,Z1511⟩,(R Z2221 u123 123),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3298,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3931,Z925,Z925⟩,Z1722,Z2382⟩,⟨⟨(R u1 Z382 1),Z3439,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z4000,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1884,Z2484⟩,⟨⟨Z565,Z3652,Z565,Z565⟩,⟨(R u91 Z1402 91),Z4081,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z2051,(R u52 Z2668 52)⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1534,Z4145,Z1534,Z1534⟩,Z2264,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3315,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z978,Z3948,Z978,Z978⟩,Z1760,Z2401⟩,⟨⟨Z442,Z3495,Z442,Z442⟩,⟨Z1202,Z4016,Z1202,Z1202⟩,(R u54 (R u6 Z1921 6) 54),(R u52 Z2544 52)⟩,⟨⟨Z609,Z3707,Z609,Z609⟩,⟨Z1418,(R Z4097 u32 32),Z1418,Z1418⟩,Z2117,(R u54 Z2755 54)⟩,⟨⟨Z777,Z3864,Z777,Z777⟩,⟨(R u91 Z1573 91),Z4161,(R u91 Z1573 91),(R u91 Z1573 91)⟩,(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u125 Z3155 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3900,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1637,Z2343⟩,⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,(R u52 Z1802 52),Z2434⟩,⟨⟨(R Z500 u27 27),Z3569,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R Z1292 u58 58),Z4038,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1979,Z2606⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1481,Z4117,Z1481,Z1481⟩,(R (R Z2191 u44 44) u59 59),Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3240 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3919,Z889,Z889⟩,(R (R Z1687 u105 105) u113 113),Z2367⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3413,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z3988,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2467⟩,⟨⟨Z533,Z3611,Z533,Z533⟩,⟨(R u91 Z1365 91),Z4055,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2022,(R u52 Z2656 52)⟩,⟨⟨(R u7 Z695 7),Z3799,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1518,Z4133,Z1518,Z1518⟩,Z2252,Z2844⟩⟩,⟨⟨⟨Z161,Z3302,Z161,Z161⟩,⟨Z931,Z3935,Z931,Z931⟩,Z1730,Z2386⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4004,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1895,(R u57 Z2490 57)⟩,⟨⟨Z575,Z3660,Z575,Z575⟩,⟨(R u91 Z1406 91),Z4085,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2061,(R u54 Z2701 54)⟩,⟨⟨(R u71 Z732 71),Z3835,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1559 u27 27) u32 32),Z4149,(R (R Z1559 u27 27) u32 32),(R (R Z1559 u27 27) u32 32)⟩,Z2268,Z2893⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,(R Z3954 u32 32),Z989,Z989⟩,Z1772,Z2412⟩,⟨⟨Z451,Z3503,Z451,Z451⟩,⟨Z1212,Z4021,Z1212,Z1212⟩,(R u70 Z1935 70),(R u54 (R u52 Z2553 52) 54)⟩,⟨⟨Z618,Z3713,Z618,Z618⟩,⟨Z1427,(R Z4101 u32 32),Z1427,Z1427⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2759 54)⟩,⟨⟨Z786,Z3874,Z786,Z786⟩,⟨Z1615,Z4165,Z1615,Z1615⟩,(R Z2302 u61 61),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3187 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3905,Z856,Z856⟩,(R u1 Z1644 1),Z2351⟩,⟨⟨(R u71 Z302 71),Z3375,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3974,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1821 u44 44),Z2450⟩,⟨⟨(R u91 Z506 91),Z3583,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1306,Z4042,Z1306,Z1306⟩,(R u71 Z1994 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3760,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1490,Z4121,Z1490,Z1490⟩,(R (R Z2195 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3253 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3923,Z896,Z896⟩,Z1701,Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3424,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z3992,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1866,Z2472⟩,⟨⟨(R Z551 u44 44),Z3632,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4059,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2038,(R u52 Z2660 52)⟩,⟨⟨(R u7 Z703 7),Z3808,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1523,Z4137,Z1523,Z1523⟩,Z2256,Z2853⟩⟩,⟨⟨⟨Z188,Z3306,Z188,Z188⟩,⟨(R u91 Z939 91),Z3939,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1741,Z2390⟩,⟨⟨Z421,Z3473,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1904 u69 69),(R u57 Z2499 57)⟩,⟨⟨Z579,Z3666,Z579,Z579⟩,⟨(R u91 Z1410 91),Z4089,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2072 57),(R u54 Z2707 54)⟩,⟨⟨Z752,Z3841,Z752,Z752⟩,⟨Z1564,Z4153,Z1564,Z1564⟩,Z2272,(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1000 u116 116),Z3958,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1777,Z2416⟩,⟨⟨Z459,Z3514,Z459,Z459⟩,⟨(R u57 Z1226 57),Z4025,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),(R (R (R (R Z2588 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3719,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1431,Z4105,Z1431,Z1431⟩,Z2156,(R u54 Z2764 54)⟩,⟨⟨Z792,Z3878,Z792,Z792⟩,Z1620,Z2330,(R (R Z3103 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3911,Z873,Z873⟩,(R u1 Z1653 1),Z2358⟩,⟨⟨(R u71 Z310 71),Z3382,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z3978,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1832,(R Z2459 u64 64)⟩,⟨⟨Z513,Z3593,Z513,Z513⟩,⟨(R (R Z1317 u89 89) u122 122),Z4046,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2002 71),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z676 70),Z3769,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1502 u32 32),Z4125,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2214,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3294,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3927,Z902,Z902⟩,Z1716,Z2378⟩,⟨⟨(R u1 Z373 1),Z3432,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z3996,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1879,Z2476⟩,⟨⟨Z556,Z3642,Z556,Z556⟩,⟨Z1390,(R Z4077 u32 32),Z1390,Z1390⟩,Z2043,(R u52 Z2664 52)⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1529,Z4141,Z1529,Z1529⟩,Z2260,Z2857⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3310,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z960 52),Z3944,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1747,Z2395⟩,⟨⟨Z433,Z3486,Z433,Z433⟩,⟨Z1194,Z4012,Z1194,Z1194⟩,(R u6 Z1914 6),(R u57 Z2506 57)⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,⟨Z1414,(R Z4093 u32 32),Z1414,Z1414⟩,(R u57 Z2080 57),Z2719⟩,⟨⟨Z768,Z3860,Z768,Z768⟩,⟨Z1569,Z4157,Z1569,Z1569⟩,Z2276,(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3328,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z3962,Z1009,Z1009⟩,Z1784,Z2421⟩,⟨⟨Z468,Z3522,Z468,Z468⟩,⟨Z1270,Z4029,Z1270,Z1270⟩,(R u7 Z1965 7),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1442,Z4109,Z1442,Z1442⟩,(R (R Z2166 u105 105) u122 122),(R u54 Z2771 54)⟩,⟨⟨(R u1 Z804 1),Z3882,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1625,Z2334,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3895,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1634,Z2340⟩,⟨⟨(R u7 Z293 7),Z3339,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z3967,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1798,Z2431⟩,⟨⟨Z478,Z3564,Z478,Z478⟩,⟨Z1286,(R Z4035 u32 32),Z1286,Z1286⟩,(R u7 Z1976 7),(R u52 Z2600 52)⟩,⟨⟨(R u6 Z648 6),Z3742,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1453 u61 61),Z4114,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2181,Z2808⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3236 u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3916,Z882,Z882⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨Z315,Z3390,Z315,Z315⟩,⟨(R u70 Z1086 70),Z3983,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1849 u116 116),Z2464⟩,⟨⟨Z528,Z3606,Z528,Z528⟩,⟨(R u91 Z1353 91),Z4052,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2016,(R u52 Z2653 52)⟩,⟨⟨(R u7 Z688 7),Z3789,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1512,Z4130,Z1512,Z1512⟩,(R (R Z2222 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3299,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z926 91),Z3932,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1724,Z2383⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,Z2485⟩,⟨⟨Z566,Z3653,Z566,Z566⟩,⟨(R u91 Z1403 91),Z4082,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2054,(R u52 Z2670 52)⟩,⟨⟨(R u71 Z727 71),Z3825,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1549,Z4146,Z1549,Z1549⟩,Z2265,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3316,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z3951,Z979,Z979⟩,Z1763,Z2409⟩,⟨⟨Z443,Z3498,Z443,Z443⟩,⟨Z1204,Z4018,Z1204,Z1204⟩,(R u6 Z1923 6),(R u52 Z2545 52)⟩,⟨⟨Z610,Z3708,Z610,Z610⟩,⟨Z1419,(R Z4098 u32 32),Z1419,Z1419⟩,Z2124,(R u54 Z2756 54)⟩,⟨⟨Z778,Z3866,Z778,Z778⟩,⟨(R u91 Z1578 91),Z4162,(R u91 Z1578 91),(R u91 Z1578 91)⟩,(R Z2299 u61 61),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3902,Z845,Z845⟩,Z1638,Z2345⟩,⟨⟨(R u7 Z297 7),Z3359,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z3971,Z1041,Z1041⟩,(R u52 Z1805 52),Z2435⟩,⟨⟨Z501,Z3570,Z501,Z501⟩,⟨(R Z1293 u58 58),Z4039,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1988 71),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1486,Z4118,Z1486,Z1486⟩,(R Z2192 u44 44),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z3241 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3920,Z892,Z892⟩,Z1693,Z2368⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),(R Z3989 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1857,Z2468⟩,⟨⟨Z539,Z3613,Z539,Z539⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4056,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z2025,(R u52 Z2657 52)⟩,⟨⟨(R u7 Z697 7),Z3803,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1519,Z4134,Z1519,Z1519⟩,Z2253,Z2845⟩⟩,⟨⟨⟨Z163,Z3303,Z163,Z163⟩,⟨(R u91 Z933 91),Z3936,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1731,Z2387⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4005,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3661,Z576,Z576⟩,⟨(R u91 Z1407 91),Z4086,(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2063,(R u54 Z2703 54)⟩,⟨⟨Z735,Z3837,Z735,Z735⟩,⟨(R u91 Z1561 91),Z4150,(R u91 Z1561 91),(R u91 Z1561 91)⟩,Z2269,Z2894⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z3955,Z994,Z994⟩,Z1773,Z2413⟩,⟨⟨Z453,Z3509,Z453,Z453⟩,⟨Z1213,Z4022,Z1213,Z1213⟩,(R u70 Z1938 70),(R u54 (R u52 Z2554 52) 54)⟩,⟨⟨Z619,Z3715,Z619,Z619⟩,⟨Z1428,Z4102,Z1428,Z1428⟩,(R Z2142 u58 58),(R u54 Z2760 54)⟩,⟨⟨Z787,Z3875,Z787,Z787⟩,⟨Z1616,Z4166,Z1616,Z1616⟩,(R u125 Z2305 125),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3194 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3906,Z860,Z860⟩,(R u1 Z1647 1),Z2354⟩,⟨⟨(R u71 Z303 71),Z3376,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z3975,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1826,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z507,Z3585,Z507,Z507⟩,⟨Z1307,Z4043,Z1307,Z1307⟩,(R u71 Z1997 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3762,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1491,Z4122,Z1491,Z1491⟩,(R Z2196 u59 59),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z3924,Z897,Z897⟩,Z1704,Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3425,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z3993,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1869,Z2473⟩,⟨⟨(R Z552 u44 44),Z3633,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4060,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,Z2039,(R u52 Z2661 52)⟩,⟨⟨(R u7 Z704 7),Z3811,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1525,Z4138,Z1525,Z1525⟩,Z2257,Z2854⟩⟩,⟨⟨⟨Z189,Z3307,Z189,Z189⟩,⟨(R u91 Z942 91),Z3940,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1742,Z2392⟩,⟨⟨Z424,Z3477,Z424,Z424⟩,⟨Z1163,Z4009,Z1163,Z1163⟩,Z1905,(R u57 Z2502 57)⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,⟨(R u91 Z1411 91),(R Z4090 u32 32),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u57 Z2074 57),(R u54 Z2710 54)⟩,⟨⟨(R Z760 u32 32),Z3854,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u91 Z1565 91),Z4154,(R u91 Z1565 91),(R u91 Z1565 91)⟩,Z2273,(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3324,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1001 u116 116),Z3959,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1778,Z2418⟩,⟨⟨Z460,Z3517,Z460,Z460⟩,⟨(R u57 Z1234 57),Z4026,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1952 u118 118),(R (R (R (R Z2589 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3721,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1434,Z4106,Z1434,Z1434⟩,Z2158,(R u54 Z2767 54)⟩,⟨⟨(R u1 Z795 1),Z3879,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1621,Z2331,(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3912,Z875,Z875⟩,(R u1 Z1655 1),Z2359⟩,⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3979,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1836,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u91 Z516 91),Z3594,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4047,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2003 71),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z677 70),Z3771,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1508,Z4126,Z1508,Z1508⟩,(R (R Z2217 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3295,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3928,Z905,Z905⟩,Z1718,Z2379⟩,⟨⟨(R u1 Z376 1),Z3433,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z3997,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,Z2479⟩,⟨⟨Z557,Z3644,Z557,Z557⟩,⟨Z1391,Z4078,Z1391,Z1391⟩,Z2045,(R u52 Z2665 52)⟩,⟨⟨(R u71 Z720 71),Z3818,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1530,Z4142,Z1530,Z1530⟩,Z2261,Z2858⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3311,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z966 52),Z3945,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1748,Z2396⟩,⟨⟨Z434,Z3488,Z434,Z434⟩,⟨Z1196,Z4013,Z1196,Z1196⟩,(R u54 (R u6 Z1915 6) 54),Z2511⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1415,(R Z4094 u32 32),Z1415,Z1415⟩,(R u57 Z2081 57),(R Z2726 u61 61)⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,⟨Z1570,Z4158,Z1570,Z1570⟩,Z2280,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3331,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3963,Z1013,Z1013⟩,Z1786,Z2425⟩,⟨⟨Z469,Z3524,Z469,Z469⟩,⟨Z1272,Z4030,Z1272,Z1272⟩,(R u7 Z1967 7),Z2594⟩,⟨⟨(R u6 Z641 6),Z3735,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1445,Z4110,Z1445,Z1445⟩,(R (R Z2167 u105 105) u122 122),(R u54 Z2775 54)⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1627,Z2335,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3896,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1635,Z2341⟩,⟨⟨(R u7 Z294 7),Z3341,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1027 u5 5),Z3968,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,Z2432⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,⟨Z1290,Z4036,Z1290,Z1290⟩,(R u7 Z1977 7),(R u52 Z2601 52)⟩,⟨⟨(R u6 Z650 6),Z3743,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1454 u61 61),Z4115,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2183,Z2811⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3237 u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3917,Z884,Z884⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3408,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1850 u116 116),Z2465⟩,⟨⟨Z530,Z3608,Z530,Z530⟩,⟨(R u91 Z1354 91),Z4053,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2017,(R u52 Z2654 52)⟩,⟨⟨(R u7 Z691 7),Z3793,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1513,Z4131,Z1513,Z1513⟩,Z2250,Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3300,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3933,Z928,Z928⟩,Z1725,Z2384⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,Z2486⟩,⟨⟨Z569,Z3654,Z569,Z569⟩,⟨(R u91 Z1404 91),Z4083,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2059,(R u52 Z2673 52)⟩,⟨⟨(R u71 Z729 71),Z3830,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1550,Z4147,Z1550,Z1550⟩,Z2266,(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z3952,Z980,Z980⟩,Z1768,Z2410⟩,⟨⟨Z448,Z3500,Z448,Z448⟩,⟨Z1207,(R Z4019 u32 32),Z1207,Z1207⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2548 54)⟩,⟨⟨Z612,Z3710,Z612,Z612⟩,⟨Z1420,(R Z4099 u32 32),Z1420,Z1420⟩,(R (R Z2138 u44 44) u58 58),(R u54 Z2757 54)⟩,⟨⟨Z781,Z3868,Z781,Z781⟩,⟨(R u91 Z1579 91),Z4163,(R u91 Z1579 91),(R u91 Z1579 91)⟩,(R Z2300 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u54 Z3178 54),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3903,Z847,Z847⟩,Z1639,Z2346⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3372,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3972,Z1045,Z1045⟩,(R u52 Z1811 52),Z2439⟩,⟨⟨(R u91 Z503 91),Z3581,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1294 u58 58),Z4040,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),Z2639⟩,⟨⟨(R u70 Z664 70),Z3758,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1487,Z4119,Z1487,Z1487⟩,(R (R Z2193 u44 44) u59 59),Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3251 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3921,Z894,Z894⟩,Z1695,Z2369⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3417,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1105 u118 118),(R Z3990 u32 32),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1860,Z2469⟩,⟨⟨(R Z549 u44 44),Z3620,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4057,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,Z2028,(R u52 Z2658 52)⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1520,Z4135,Z1520,Z1520⟩,Z2254,Z2849⟩⟩,⟨⟨⟨Z164,Z3304,Z164,Z164⟩,⟨(R u91 Z935 91),Z3937,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1733,Z2388⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4006,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1901 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z577,Z3663,Z577,Z577⟩,⟨(R u91 Z1408 91),Z4087,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u57 Z2067 57),(R u54 Z2704 54)⟩,⟨⟨Z739,Z3839,Z739,Z739⟩,⟨Z1562,Z4151,Z1562,Z1562⟩,Z2270,Z2895⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z3956,Z998,Z998⟩,Z1774,Z2414⟩,⟨⟨Z454,Z3510,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4023,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1944 70),(R u52 Z2557 52)⟩,⟨⟨(R Z627 u69 69),Z3716,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1429,Z4103,Z1429,Z1429⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2761 54)⟩,⟨⟨Z789,Z3876,Z789,Z789⟩,⟨Z1617,Z4167,Z1617,Z1617⟩,(R Z2324 u105 105),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3210 u118 118) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3907,Z868,Z868⟩,(R u1 Z1649 1),Z2356⟩,⟨⟨(R u71 Z308 71),Z3378,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z3976,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1827,(R Z2457 u44 44)⟩,⟨⟨(R u91 Z510 91),Z3589,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1309,Z4044,Z1309,Z1309⟩,(R u71 Z1999 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3763,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1499,Z4123,Z1499,Z1499⟩,Z2203,Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3291,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3925,Z898,Z898⟩,Z1707,Z2376⟩,⟨⟨Z368,Z3427,Z368,Z368⟩,⟨(R u7 Z1124 7),Z3994,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1874 u5 5),Z2474⟩,⟨⟨(R Z553 u44 44),Z3635,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1375,Z4061,Z1375,Z1375⟩,Z2040,(R u52 Z2662 52)⟩,⟨⟨(R u7 Z706 7),Z3813,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1526,Z4139,Z1526,Z1526⟩,Z2258,Z2855⟩⟩,⟨⟨⟨Z190,Z3308,Z190,Z190⟩,⟨Z947,Z3942,Z947,Z947⟩,Z1744,Z2393⟩,⟨⟨Z425,Z3481,Z425,Z425⟩,⟨(R Z1187 u32 32),Z4010,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1909 6),(R u57 Z2503 57)⟩,⟨⟨Z590,Z3684,Z590,Z590⟩,⟨Z1412,(R Z4091 u32 32),Z1412,Z1412⟩,(R u57 Z2076 57),Z2712⟩,⟨⟨(R Z763 u32 32),Z3858,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R u91 Z1566 91),Z4155,(R u91 Z1566 91),(R u91 Z1566 91)⟩,Z2274,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3325,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1002 u116 116),Z3960,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1780,Z2419⟩,⟨⟨Z463,Z3519,Z463,Z463⟩,⟨(R u57 Z1235 57),Z4027,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1436,Z4107,Z1436,Z1436⟩,Z2161,(R u54 Z2768 54)⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1622,Z2332,(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,(R Z3913 u32 32),Z876,Z876⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3980,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1846 u116 116),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u91 Z519 91),Z3595,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4049,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2004 71),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z679 70),Z3773,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1509,Z4127,Z1509,Z1509⟩,(R (R Z2219 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3296,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z919 u27 27),Z3929,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1720,Z2380⟩,⟨⟨(R u1 Z377 1),Z3434,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z3998,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,Z2482⟩,⟨⟨Z558,Z3645,Z558,Z558⟩,⟨Z1395,Z4079,Z1395,Z1395⟩,Z2048,(R u52 Z2666 52)⟩,⟨⟨(R u71 Z721 71),Z3820,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1531,Z4143,Z1531,Z1531⟩,Z2262,Z2859⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3313,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z967 52),Z3946,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1751,Z2398⟩,⟨⟨Z437,Z3489,Z437,Z437⟩,⟨Z1198,Z4014,Z1198,Z1198⟩,(R u6 Z1918 6),Z2541⟩,⟨⟨(R Z602 u5 5),Z3697,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1416,(R Z4095 u32 32),Z1416,Z1416⟩,(R u57 Z2083 57),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z772,Z3862,Z772,Z772⟩,⟨(R u91 Z1571 91),Z4159,(R u91 Z1571 91),(R u91 Z1571 91)⟩,Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3333,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1015,Z3964,Z1015,Z1015⟩,Z1789,Z2427⟩,⟨⟨Z472,Z3545,Z472,Z472⟩,⟨Z1274,Z4031,Z1274,Z1274⟩,(R u7 Z1968 7),(R u52 Z2595 52)⟩,⟨⟨(R u6 Z642 6),Z3737,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1450 u61 61),Z4111,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2168 u105 105) u122 122),(R u54 Z2776 54)⟩,⟨⟨(R u1 Z808 1),Z3884,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1628,Z2336,(R u125 (R u121 Z3142 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
