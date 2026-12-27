import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2473393 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473729) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 105565935583390) (lf 1153045214564843680)) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (lf 7315365933) (lf 56630687899719) (lf 13355938164705535279146)) (node (node (lf 87421443301523) (lf 12080701492) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 1062963875027697860) (lf 1657386792662171728)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 14430036119) (lf 3326221))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 123159664394326) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 1603336999258325028)) (node (node (lf 401425) (lf 3473789) (lf 401425) (lf 401425)) (lf 7449485359) (lf 1646665) (lf 68726792478821)) (node (node (lf 101715631349909) (lf 15301927012) (lf 101715631349909) (lf 101715631349909)) (lf 1396149973103820838) (lf 16040714439) (lf 16712016057)) (node (node (lf 123705863954589) (lf 14631108648) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 5704851481) (lf 3244315))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 128104984289417) (lf 128657893703776) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 1612345298024710182)) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1663051) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 12080783412) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 1008921229322190992) (lf 901182)) (node (node (lf 3422871587) (lf 126455917625396) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 68725718556701) (lf 3162411))) (node (node (node (lf 630829) (lf 3391851) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 16643981424) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 136904835899593)) (node (node (lf 117110136283283) (lf 15436128358) (lf 117110136283283) (lf 117110136283283)) (lf 797232803100295312) (lf 1679437) (lf 62129856897071)) (node (node (lf 10805813403) (lf 15302008932) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 14295793812) (lf 3227907)) (node (node (lf 88255274378863047984037892) (lf 138550948364346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 1008928926708908190) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260913) (lf 6778806339)) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 98531217785703672605851654) (lf 130307900137643)) (node (node (lf 963853893275631750) (lf 12886007872) (lf 963853893275631750) (lf 963853893275631750)) (lf 11363464596172608667668) (lf 7449747535) (lf 1657386792527724592)) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 8120885333) (lf 3260687))) (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (node (lf 10920724719606218145828) (lf 14362214486) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197728417) (lf 128108474179749)) (node (node (lf 1450129) (lf 1089543) (lf 1450129) (lf 1450129)) (lf 4228243495) (lf 44535120437257) (lf 68726792478765)) (node (node (lf 828750302635278472) (lf 15704580202) (lf 828750302635278472) (lf 828750302635278472)) (lf 1396149972701069334) (lf 62127843434573) (lf 208915598770268)) (node (node (lf 106113677893785) (lf 128654135607336) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 8120967193) (lf 3277089))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 126459138850916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 131407277777063)) (node (node (lf 29138736029715) (lf 13422862408) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 120410416455883) (lf 1135037413930598604)) (node (node (lf 981871590655615122) (lf 12886089792) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 5839151171) (lf 141304224751841)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 6510338127) (lf 3309867))) (node (node (node (lf 1679505) (lf 3309933) (lf 1679505) (lf 1679505)) (lf 837765199746654370) (lf 125907840311491) (lf 1117020816129425608)) (node (node (lf 117110136348821) (lf 1089648) (lf 117110136348821) (lf 117110136348821)) (lf 434227) (lf 5436448837) (lf 7449960527)) (node (node (lf 12684894365) (lf 15704662122) (lf 12684894365) (lf 12684894365)) (lf 864792845361676440) (lf 14295793812) (lf 3449251)) (node (node (lf 99517413499043) (lf 14631305280) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 53332690051153) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 123159530176596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208974138999439392) (lf 6913024035)) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (lf 12684992677) (lf 118211393167559) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 14228185172) (lf 18143619768341) (lf 18143619768341)) (lf 101167217803412) (lf 14027448523) (lf 203416228479026)) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 6510272537) (lf 3522835))) (node (node (node (lf 1220741) (lf 3227987) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 15302606948) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545760) (lf 1062977070777794724)) (node (node (lf 1812111379) (lf 1187973) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 128107132035269) (lf 68727060930637)) (node (node (lf 1270031589472165906) (lf 16644104312) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 3825639449) (lf 62128917192781) (lf 17181941996)) (node (node (lf 7084274890716363292816) (lf 102266661453876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 14899962010) (lf 3309861))) (node (node (node (lf 7379382255801213173892) (lf 3457381) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 138553766936676) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 15503777959)) (node (node (lf 46732801155093) (lf 14362386518) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 129207314784459) (lf 1135037413527748780)) (node (node (lf 1946378261) (lf 14228267092) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 5704933397) (lf 141304157634784)) (node (node (lf 29139809902627) (lf 117660227125306) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 12913153249393488019486) (lf 3309873))) (node (node (node (lf 1679517) (lf 3342703) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 125908377215173) (lf 1117020815994978472)) (node (node (lf 7822230220957885309060) (lf 16912523388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 483379) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 1116998273120665752) (lf 6376054807) (lf 3178761)) (node (node (lf 125905692598437) (lf 128655746220096) (lf 125905692598437) (lf 125905692598437)) (lf 516155) (lf 141302345490641) (lf 3178813)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 14227996756) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 1876069)) (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 7896134315035445444742) (lf 62129722712165)) (node (node (lf 84122774184073) (lf 1785991) (lf 84122774184073) (lf 84122774184073)) (lf 4228325399) (lf 13893198023) (lf 16644882646)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 6510256201) (lf 3211543))) (node (node (node (lf 188423) (lf 3178845) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 16644784248) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 1892455)) (node (node (lf 5570224147) (lf 11275378728) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 8560226109437932765320) (lf 110016382146554406048989228)) (node (node (lf 102814874558611) (lf 10201735192) (lf 102814874558611) (lf 102814874558611)) (lf 8120705081) (lf 123709085573325) (lf 16980476092)) (node (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 68725987057749) (lf 3309863))) (node (node (node (lf 630801) (lf 3424615) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 128108608659625)) (node (node (lf 99516071190675) (lf 15033475168) (lf 99516071190675) (lf 99516071190675)) (lf 91882494649641645356941328) (lf 129207314768067) (lf 62129856929871)) (node (node (lf 6241394717) (lf 1786001) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 6241820741) (lf 3162371)) (node (node (lf 55528357437477) (lf 126456320278586) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 123710025162959) (lf 3424565))) (node (node (node (lf 385041) (lf 3457393) (lf 385041) (lf 385041)) (lf 4094042157) (lf 8412670170696942895236) (lf 59930565173291)) (node (node (lf 5838675991) (lf 10201653272) (lf 5838675991) (lf 5838675991)) (lf 1482805) (lf 15906480331) (lf 131407344877742)) (node (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516127) (lf 140752589668560) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 2751782947) (lf 126457259802696) (lf 2751782947) (lf 2751782947)) (lf 105565935485086) (lf 140752589553824)) (node (node (lf 647215) (lf 3473779) (lf 647215) (lf 647215)) (lf 11879686315) (lf 56630687883331) (lf 13355929156955920744490)) (node (node (lf 118207768879251) (lf 12482723847) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782356) (lf 1695823) (lf 1657386792662171696)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 122060220711062) (lf 3162383))) (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 125358687682646) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728441) (lf 1603340847750348836)) (node (node (lf 663569) (lf 3539325) (lf 663569) (lf 663569)) (lf 3154468903) (lf 4899528773) (lf 59930565189709)) (node (node (lf 720660063086346376) (lf 15435874311) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396149973103820822) (lf 16040845519) (lf 140754200363192)) (node (node (lf 106113677910169) (lf 123156577386536) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 8120868889) (lf 3277083))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 15033303136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 1612349146650951718)) (node (node (lf 10403111059) (lf 12885426181) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 1486230763086635074) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 12482723857) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 5839167571) (lf 770110)) (node (node (lf 6644097059) (lf 128654940913716) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 12839366271999003951132) (lf 3195179))) (node (node (node (lf 9887797121271134814212) (lf 3441003) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 16912449648) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 136904835899561)) (node (node (lf 99516339658901) (lf 15704342533) (lf 99516339658901) (lf 99516339658901)) (lf 864788446912544912) (lf 5167996997) (lf 7584211023)) (node (node (lf 10537361557) (lf 15435874321) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 1745044) (lf 3285391)) (node (node (lf 95119098552483) (lf 109964048269376) (lf 95119098552483) (lf 95119098552483)) (lf 4362592315) (lf 1008928926440472734) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 138551887888456) (lf 6912548903) (lf 6912548903)) (lf 11806208975238779568176) (lf 6778806307)) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 963857191877664902) (lf 13422362631) (lf 963857191877664902) (lf 963857191877664902)) (lf 103915996881045) (lf 6375989323) (lf 811091)) (node (node (lf 14966595743) (lf 126454038577176) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 5839167513) (lf 3293455))) (node (node (node (lf 303109) (lf 3244369) (lf 303109) (lf 303109)) (node (lf 10920724715757726105608) (lf 136353804124246) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197630113) (lf 130307497435301)) (node (node (lf 1712273) (lf 1106053) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 12101424440460528091144) (lf 68727060930661)) (node (node (lf 828750302635262088) (lf 917511) (lf 828750302635262088) (lf 828750302635262088)) (lf 1515577) (lf 62127843434569) (lf 208915598770236)) (node (node (lf 123705863938201) (lf 11275206696) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 8120770585) (lf 3178789))) (node (node (node (lf 79791760533807327459983364) (lf 3375461) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 128658162139236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 15638257831)) (node (node (lf 29139004465171) (lf 14227767301) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446959) (lf 129206509478091) (lf 1135037413930598572)) (node (node (lf 981886983818403986) (lf 13422362641) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119897) (lf 5839151123) (lf 141304224751809)) (node (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 6510338079) (lf 3178801))) (node (node (node (lf 1286277) (lf 3342701) (lf 1286277) (lf 1286277)) (lf 1053937981860438178) (lf 125908377182403) (lf 1117020816129425576)) (node (node (lf 6641530511650192507012) (lf 16643981317) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 6241787981) (lf 7449960495)) (node (node (lf 12684861589) (lf 917521) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764072) (lf 1761367) (lf 3482023)) (node (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (lf 532543) (lf 6510338129) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 125358553464916) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 7181459523)) (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 127007486189767) (lf 129758144315562)) (node (node (lf 1677910037) (lf 14362001415) (lf 1677910037) (lf 1677910037)) (lf 103366241058964) (lf 14027448519) (lf 2040039)) (node (node (lf 12819095703) (lf 138548666662936) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 8120885321) (lf 3178773))) (node (node (node (lf 1351813) (lf 3424597) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 15436824678) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 127558718357668)) (node (node (lf 3422724115) (lf 10200743941) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 128106595131529) (lf 68727060930605)) (node (node (lf 1270046982769180699) (lf 16912449543) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 8120639541) (lf 62128917192777) (lf 140754468831420)) (node (node (lf 8264866511433774596240) (lf 105565196386356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714830349899919622172) (lf 122060489179290) (lf 3162407))) (node (node (node (lf 7379454313395251101828) (lf 3539301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 128658296356966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 1071984270166769830)) (node (node (lf 46732801187861) (lf 1785861) (lf 46732801187861) (lf 46732801187861)) (lf 91880723694654925561987088) (lf 120410416439491) (lf 1957999)) (node (node (lf 4093878299) (lf 14362001425) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 51132995625029) (lf 141304157634752)) (node (node (lf 55528088969251) (lf 14631256122) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 123710025195735) (lf 3326257))) (node (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 125908377247941) (lf 1925227)) (node (node (lf 1237015) (lf 1105937) (lf 1237015) (lf 1237015)) (lf 417827) (lf 7315628109) (lf 131407411994831)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 52232641470535) (lf 3211529)) (node (node (lf 125906229469349) (lf 12885819456) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 123710025113761) (lf 3195197)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 136353669906516) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691323553) (lf 59930162520101)) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 8486430125394151096454) (lf 68727060930667)) (node (node (lf 101715094462613) (lf 15033171975) (lf 101715094462613) (lf 101715094462613)) (lf 4228276263) (lf 14966972619) (lf 2039929)) (node (node (lf 1318945) (lf 109962437656616) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 8120967253) (lf 3227927))) (node (node (node (lf 319495) (lf 3195229) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 16913219708) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 61029808365607)) (node (node (lf 5570256915) (lf 12080021509) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 1044945627757707400) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 11274616849) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 123709085573321) (lf 140754468831420)) (node (node (lf 3422855203) (lf 14631206964) (lf 3422855203) (lf 3422855203)) (lf 139101174472891) (lf 68725987057741) (lf 3408169))) (node (node (node (lf 237573) (lf 3457383) (lf 237573) (lf 237573)) (node (lf 102815948431523) (lf 15704391786) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 136904835915977)) (node (node (lf 117108257235091) (lf 15301640197) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 981897982156300482) (lf 62129856929839)) (node (node (lf 4093878293) (lf 15033171985) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 6241820693) (lf 3187075)) (node (node (lf 55528894308389) (lf 128655343566906) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 123710025162911) (lf 3473717))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (lf 7315267629) (lf 8412670172895966150788) (lf 61030076801067)) (node (node (lf 5838659603) (lf 11274616839) (lf 5838659603) (lf 5838659603)) (lf 33538930286643) (lf 14027432133) (lf 131407076245678)) (node (node (lf 4228112411) (lf 102264782405656) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 14967038151) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 117661166649416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405487) (lf 123709957996704) (lf 3375425))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 128656283091016) (lf 56627600613411) (lf 56627600613411)) (lf 105015844126878) (lf 6913040483)) (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11611234469) (lf 56630687948871) (lf 13355938164155175485482)) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (lf 11363446580124630417428) (lf 5436465223) (lf 13577312605488510795824)) (node (node (lf 10805829787) (lf 14630977560) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 6510272597) (lf 3211535))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 126458199326806) (lf 31338833174565) (lf 31338833174565)) (lf 106115557105825) (lf 130307766132933)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (lf 4228243499) (lf 5436416071) (lf 59930565189677)) (node (node (lf 828750302635278484) (lf 15436144742) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396146674166186006) (lf 8781650092566125297862) (lf 2072701)) (node (node (lf 123705863954585) (lf 125355600674856) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 8120967241) (lf 3178785))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 13208364209366475784230)) (node (node (lf 84672462880915) (lf 12885991488) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 1486246156383649867) (lf 139104127590605)) (node (node (lf 120409073868947) (lf 12483436602) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023605) (lf 5704933443) (lf 7382745150)) (node (node (lf 6644129827) (lf 12080513076) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 1826911) (lf 3244331))) (node (node (node (lf 1286289) (lf 3457387) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 128108474212521)) (node (node (lf 117108525703317) (lf 15704563818) (lf 117108525703317) (lf 117108525703317)) (lf 864788446912512144) (lf 6241755211) (lf 7584210991)) (node (node (lf 12684861595) (lf 15436226662) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 14295793812) (lf 3350935)) (node (node (lf 99517145063587) (lf 116561118134336) (lf 99517145063587) (lf 99517145063587)) (lf 4362592315) (lf 1843297) (lf 3473719)))) (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (node (lf 6912532515) (lf 117661971955796) (lf 6912532515) (lf 6912532515)) (lf 11806208975238779568160) (lf 7181492323)) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (lf 12685025453) (lf 118210990497987) (lf 130857723322570)) (node (node (lf 963857191810515078) (lf 13422878792) (lf 963857191810515078) (lf 963857191810515078)) (lf 103366442524836) (lf 6375989319) (lf 811059)) (node (node (lf 10671579287) (lf 128653061865496) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 6510272585) (lf 3326223))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 10920724719606218145800) (lf 138552827412566) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7121298999747529801888) (lf 129757943210180)) (node (node (lf 1204243) (lf 1187845) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 128106595147973) (lf 62129722662989)) (node (node (lf 1269787) (lf 1106032) (lf 1269787) (lf 1269787)) (lf 4362543157) (lf 62128917192783) (lf 208915598639164)) (node (node (lf 123708011454621) (lf 136350717116456) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 122610245001371) (lf 3195173))) (node (node (node (lf 110512261243017) (lf 3391845) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 15301738596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 14228168788) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 120410282221763) (lf 1067481769849749676)) (node (node (lf 1286173) (lf 13422960712) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 12470386349580669698066) (lf 141304224555201)) (node (node (lf 93469629776035) (lf 109963645616186) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 6376054863) (lf 3211569))) (node (node (node (lf 1417349) (lf 3285391) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 117111747322053) (lf 1049465172316979368)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 7315529805) (lf 7449927759)) (node (node (lf 846764701413228692) (lf 1187952) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120764056) (lf 6376054867) (lf 3547567)) (node (node (lf 125906229436579) (lf 125357211287616) (lf 125906229436579) (lf 125906229436579)) (lf 4362592303) (lf 6510338081) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 126458065109076) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389105) (lf 7181459491)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 127008023060679) (lf 130857655943338)) (node (node (lf 3825410071) (lf 14362402902) (lf 3825410071) (lf 3825410071)) (lf 846777897163456660) (lf 14966989007) (lf 2040023)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 5839069209) (lf 3227925))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (node (lf 101716705222821) (lf 15705260138) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933327044768) (lf 129757741613220)) (node (node (lf 5570207763) (lf 10201636888) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 1044949476249747652) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 16912539772) (lf 102815008792731) (lf 102815008792731)) (lf 4362543145) (lf 101553310987325458780586000) (lf 17181941948)) (node (node (lf 1335331) (lf 109963242962996) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 14698496154) (lf 3211559))) (node (node (node (lf 237585) (lf 3359079) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 15435956326) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505150531) (lf 136904835916005)) (node (node (lf 83418980732527781374738436) (lf 1785989) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 129206509461699) (lf 62129856929895)) (node (node (lf 6241361947) (lf 14362484822) (lf 6241361947) (lf 6241361947)) (lf 106115288703145) (lf 51132995624981) (lf 141304157438144)) (node (node (lf 55528894275619) (lf 123157785346106) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 123710025195727) (lf 3375413))) (node (node (node (lf 918828892453732484) (lf 3408241) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234859) (lf 7822338331541218279556) (lf 61030211084387)) (node (node (lf 1677910035) (lf 1187975) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 14027432139) (lf 131407411994799)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 52232641470487) (lf 3227913)) (node (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 141302345490593) (lf 3277117)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 138552693194836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744817) (lf 1603340847750594628)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (lf 3288719399) (lf 8486466154191170060422) (lf 62129722712141)) (node (node (lf 88520954929289) (lf 15033491552) (lf 88520954929289) (lf 88520954929289)) (lf 3422871575) (lf 16040714443) (lf 25233924152)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 6510256153) (lf 3162395))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 125359358771296) (lf 128104447385737) (lf 128104447385737)) (lf 5033730115) (lf 1612349146651181126)) (node (node (lf 82814444134824463330082835) (lf 12080685108) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 1044949476249747592) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 11275477032) (lf 120409073885339) (lf 120409073885339)) (lf 8120639529) (lf 123709085556937) (lf 7449862207)) (node (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 68725987057693) (lf 3457321))) (node (node (node (lf 368669) (lf 3539303) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 15301910628) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 1053955576194228418) (lf 7584211047)) (node (node (lf 6241361941) (lf 15033573472) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 12544200348022960848916) (lf 3195139)) (node (node (lf 55528894341157) (lf 12483166266) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 122610245099727) (lf 3522869))) (node (node (node (lf 647175) (lf 3359091) (lf 647175) (lf 647175)) (lf 4094009381) (lf 8412670172896167501956) (lf 13355938164705535475786)) (node (node (lf 5838725143) (lf 11275395112) (lf 5838725143) (lf 5838725143)) (lf 33538930286629) (lf 15906513101) (lf 62129856946257)) (node (node (lf 6375596059) (lf 105563317338136) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 122609976533143) (lf 3260685)) (node (node (lf 8412526040113556504708) (lf 14631370824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405471) (lf 140752589668512) (lf 3408193))))) (node (node (node (node (node (lf 548871) (lf 3391811) (lf 548871) (lf 548871)) (node (lf 3154452519) (lf 13422690376) (lf 3154452519) (lf 3154452519)) (lf 1581121) (lf 7181475939)) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (lf 12684992683) (lf 98530627489893313900199942) (lf 131407546245323)) (node (node (lf 711652314142883974) (lf 12885426183) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464594523139899412) (lf 6376005711) (lf 1657386792661942320)) (node (node (lf 10805829783) (lf 123155503644696) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 5839167561) (lf 3244303))) (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (node (lf 31339370061863) (lf 128657222615126) (lf 31339370061863) (lf 31339370061863)) (lf 141300197728433) (lf 130307766132901)) (node (node (lf 1319057) (lf 1105925) (lf 1319057) (lf 1319057)) (lf 7449468971) (lf 5436416069) (lf 68726792478797)) (node (node (lf 828746454143238280) (lf 15704342535) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396149973103722518) (lf 1712209) (lf 68726792364093)) (node (node (lf 123708011454623) (lf 126455112319016) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 6510157849) (lf 3211553))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 16040927463)) (node (node (lf 1220629) (lf 13422362629) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 113813212455107) (lf 139104127590573)) (node (node (lf 837756402579759250) (lf 12885426193) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 5704933395) (lf 7382745150)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 6510338135) (lf 3260715))) (node (node (node (lf 1417361) (lf 3195245) (lf 1417361) (lf 1417361)) (lf 129205167022243) (lf 117111747289283) (lf 136904835670185)) (node (node (lf 117110136316053) (lf 917509) (lf 117110136316053) (lf 117110136316053)) (lf 864788446778294416) (lf 7315497035) (lf 7449960551)) (node (node (lf 10805813397) (lf 15704342545) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 14295793812) (lf 3416479)) (node (node (lf 125905424130211) (lf 117660629778496) (lf 125905424130211) (lf 125905424130211)) (lf 4362592303) (lf 6510338141) (lf 3522871)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 14631469140) (lf 6912598055) (lf 6912598055)) (lf 11806208975238511067168) (lf 6913024067)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 127007083520195) (lf 130857723322538)) (node (node (lf 1253401) (lf 14227767303) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 7449862223) (lf 679987)) (node (node (lf 12819095707) (lf 10201464856) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 8120967255) (lf 3391763))) (node (node (node (lf 1122437) (lf 3162451) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218129416) (lf 15034171488) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602264933595545776) (lf 129757943210148)) (node (node (lf 1543675923) (lf 1089553) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 128107132035271) (lf 62129722662957)) (node (node (lf 32437539397651) (lf 16643981319) (lf 32437539397651) (lf 32437539397651)) (lf 3825639465) (lf 62127843418185) (lf 141304224653501)) (node (node (lf 123708011454617) (lf 138549740404776) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 14899962058) (lf 3227941))) (node (node (node (lf 6198790635083801870468) (lf 3424613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 16040911015)) (node (node (lf 29139004497941) (lf 14362001413) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 129206375243971) (lf 1135037413930401964)) (node (node (lf 2214830107) (lf 14227767313) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 1744981) (lf 141303956119745)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 6376054815) (lf 3244337))) (node (node (node (lf 1417373) (lf 3309935) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 125907840344261) (lf 1117020816129196200)) (node (node (lf 7822230220957683957892) (lf 16912449541) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 6241755205) (lf 7449927727)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 6376054855) (lf 3383707)) (node (node (lf 99517413531813) (lf 126456722931776) (lf 99517413531813) (lf 99517413531813)) (lf 4362592287) (lf 53332689952801) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 128657088397396) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 106993846205060452603936802)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 127008023109831) (lf 1941613)) (node (node (lf 88520954929301) (lf 1785863) (lf 88520954929301) (lf 88520954929301)) (lf 4228325415) (lf 16040730831) (lf 1892567)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 8120885273) (lf 3277077))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 1785968) (lf 97318121808009) (lf 97318121808009)) (lf 9445602263833815416992) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 11274616837) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 936859236700815496) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 10200743953) (lf 120407194837147) (lf 120407194837147)) (lf 4362543129) (lf 114912858317001) (lf 140754468831420)) (node (node (lf 2617548835) (lf 116560312827956) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 122060489179290) (lf 3227943))) (node (node (node (lf 368657) (lf 3408231) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 55531042021443) (lf 128108608659657)) (node (node (lf 86321931657363) (lf 15033171973) (lf 86321931657363) (lf 86321931657363)) (lf 91882494649641645491191824) (lf 129207314800843) (lf 7584211051)) (node (node (lf 2214830101) (lf 1785873) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 46734814781461) (lf 141303889002688)) (node (node (lf 29140078370853) (lf 125356808634426) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 123710025195679) (lf 3391797))) (node (node (node (lf 253969) (lf 3441009) (lf 253969) (lf 253969)) (lf 3288703013) (lf 8412634141899923931268) (lf 61030211084331)) (node (node (lf 2080579607) (lf 10200743943) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 13758980293) (lf 131407344877774)) (node (node (lf 6375612447) (lf 92369177608216) (lf 6375612447) (lf 6375612447)) (lf 34638576115755) (lf 52232641372183) (lf 3178765)) (node (node (lf 6641602578041397330052) (lf 138551351017536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516143) (lf 141302345375905) (lf 3309885)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 14631485526) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744801) (lf 1603340847750594596)) (node (node (lf 270353) (lf 3441021) (lf 270353) (lf 270353)) (lf 4228259887) (lf 8486466157489704943750) (lf 62129722712109)) (node (node (lf 88520954912905) (lf 15301640199) (lf 88520954912905) (lf 88520954912905)) (lf 4228177943) (lf 14966972615) (lf 17249018089)) (node (node (lf 87046200935750735069642768) (lf 117659019165736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860085) (lf 8120868937) (lf 3195163))) (node (node (node (lf 1122439) (lf 3342685) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 126458870415456) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 1612349146651181094)) (node (node (lf 10134659219) (lf 12482723845) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 1044949476249731208) (lf 130307900350637)) (node (node (lf 102815008776339) (lf 12080021521) (lf 102815008776339) (lf 102815008776339)) (lf 8120639513) (lf 941365585509941392) (lf 901214)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 68725718556749) (lf 3522857))) (node (node (node (lf 630813) (lf 3359083) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 97926090784102505085681668) (lf 128108608430249)) (node (node (lf 117108525670547) (lf 15435874309) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 1053962173398221003) (lf 62129856897103)) (node (node (lf 6241624093) (lf 15301640209) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 1745092) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 122610245099679) (lf 3359031))) (node (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (lf 7315234853) (lf 1630279) (lf 13355938164705535475754)) (node (node (lf 84023517438318590189256710) (lf 12080021511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339638464533) (lf 15906480325) (lf 62129856946225)) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 14967038103) (lf 3293453)) (node (node (lf 8412526040113757855876) (lf 123158724870216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105565935583406) (lf 1153045214564843680) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p2473393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4431f8b2110fd1f8e44787e297d7223c42c4b1983b60c0458c8af6961f076c5874be985a21c0a591cb2306452f9e36b873e97cb2b5c30f4be38c0e187a401c4dd0b6d1db63b6880297c3212c30f4bdf8dce18f25eec5c70e7d2f6e07c8bd985e20c8a53dca7b109d2f5e299870097ab14cc384494587c20fc421983bb12892f4e373863e97a315243ac4bcf8b8a16ba5e6c0f917970f8c1914bc988a2159a5e3c6970e712f162a28547153d2f0e350872a9783181c55ac6990c391d7644b875c8ebf1d7c22b8ab495572aac0424bbf85d20c8a342c6850cfe139c2614bbd8dce231a5ddc39308192ee61a282eb07260c025dbc5c50b611dde3bb806294fb29f4446475b87c20e1a3acc75b0eb12ed61d3872c976703441814bb18c3a2ebe53e884e90df0214378878b108e21ba40ec89510390f6622584f708f50f5e1ec806f07ad2c761e78b1c975b13f427d862c97532ea45d5c6c50e612ea65988730974f06b42fe4ba58e621b14363807517470f3c39a4ba186c22e7e0d781288f7b0f2c187476b8f7a1dac5cec8910e392e6e0738124973316244654b97842609223b3c7d70ece2d2e445871c96771b4c39f4b2f88e215a2592c3f116cd231e1f5874091870eec39a48b3951e1ce2428c3c10e690456475811506321c4c46f8715119e15c447386dd0e8d0ade15b821e822b23ac59d88c711760454459802b0052230c38988df05d20c143eb87db0ece1dac3dd88510e462ddc46d8663165e22da461c36506ce230c45b871311be082c1f58b24967723ac46388bb16962e5c46b874f0e92230c47788e707d62cea5cbc8e70b8e1c4c46f8b958dba1cfa5bec5c717252d2e5be88ea965f00ac0138b4a918f2df408a88b3165e231a5a5c20b045520d64528834965f2df45ca88c30e9e235c08a88b30b0a2e4446548c786be1c8c3898b9111be232c2c388c70cce2d2c5974b9596fa15c45c9c3eb0e852e460738562971f0b441174b5795f2212a597c6610cb62d5c5974b8d8bda103a5abc8df16ae236a5c5c5270bfd1fce44b87f297131834240863c96bb141c5ae4841912a21023c6c3b506191d9604287650f191d8e3c48763108a17425c3c39f06f52e1646f8b7711b52e0e1748304822b03e408a4b8187821ce25abcb6516ed0c7e0a2838e822b233c08a80f316fa0c7c475476f87961cd218fc8e70e2e2d5c46f831f0e3a1b74444876f10aa190c5bfc73f08fe17142c147bf8eda1efa5bec715119d2dee376873e96f32dcc3964b77805a00ac5874b7588e218b25b9ca7b0fb12dc636e8b6f8c0a18f25b6c6050c812dae3028b698dba18fa5b3c5c70e852d965ac87ba96c70af404c4b6188fe18f25afcb5b0ff92d76284873e965f00ac0138667165d2c6e58d871c96b722743eb4b59913a21325abc71711be239c5aac6dd0e811916373864496a711b42af4b518fbe22943fd47698ed222323cec8950f392d3e444871c969b223444787fe9697082c45b4b498ed2223438e4b47832e100a5a2c7430a1e1d025a1c3910e691e7e44b879e96831b8c39f4b3f87820e2259ec30b0c692cee0158029074e0c243eb87d90ece1da43fe889f0e82102c37f872a96732244566863e966f0e643964b358ed61ef2599c5dd09ae16da598c6c700e92cbe11588b68f331e7c44b8798965b171439f4b2b91162ca644e889a964f17143a14b25805600a4174830506422c8e54b87d496431d9c42b4b0d961a1ef258fc1f306191f763b687dc963b0f3403a4b1b911622743eb830496332afc3ed4b178d56236a58acaf911112c4e3838b11911a223c43b4b0f8c0a1882586c87b11211ede44387b696170de43f4c76f0fd12c261758b07805600a41824b0588e212fa580c08516021e12581c6bb0e652c063af879f02612bfe3c38817910e205a56acad50fad2bf63d187c790da1f1a57dc2eb073e0c0257cc8a510a92bde22d862095eb181430f4af38d621acc0314af181c2158a577c81d112a2022576c6330c5e13fc23a4aeb84ce1a52574c6070d3219fa573c6070d4219f2572c89910bf229442f4ae3827a05140a18ae30046096c130807509920262571c13d02861334269807504ae0262570c4f9051201d256fc6d5147d2b7627c85b495b716bc56cc4f90e612b5e4268ad5913a222a569c71d14892b4607e80fb15952b3e3f28acd90f6216a565c20d041e2a06540800e9593073c31a4ac7818e0c12562c389032e16c2561c1450b612b061fe8388957f1dac4284abd81f20c8a55dc20b06412ae634685230b5d2ade3b387d706052ad63ae800e956718d4316866303ed2a7600781dd15392ac61e28a8e955f1a3c34a829509f201d2556c2bd03992aae3c28aa980c62a9e3af8778954b1b5431f4aa38eb603343acc759001d2a8626c8692953f003c54ec0630eb222543bb4a9b86422a664448a97914a1f7a549ca930f052a561448386952722544134a9188ce157a547c6c30d8201d2546c3b507112a2e1f8874095131aac543c3a70e552a162458a8389a6113a540c0850eba225c3c24a7f8f0a021253ec72914f71da444f4a7981ce159253bca690abe11c453aca75144216944fd4a758b1e164c4ff4a7386560c34538c333067226ca537ca230b1e28f2534ca6914db29ac506858f142129ae2cd8589144129a650d8a2b0b0a2912533c0310182058c0a3808700e9) (q (ReplayFast.packedGroup 6 0x23343ef8ac70c32199458f8715136e286c174833315261c744458891113a21ec44d87d710f22e7c2178431058a0b7c50c86dd0e061c1c34b85271912260464b87331439325e199871d112221ec42d86dd192621e4445889d0fae0ba43a083f907ee3282649c20d0c2218fa644c665009a06a464484be973f2544466839107760ee41db8301192e2872549c71514362c7c4db833309421c74448887b10f22e7c162842714321b7438187070d2e13b439c894f121e1d442f2873f0e822d7429a818307ee2a4a5cfc665163e26dc174871514360ccc38e888b113a1f5c649889110f6216c50c871512a22e7c36e8951119a1d4439f85c519460ee421483b700ea329629e85fa994710b40d38c9d922225441c3858308fe124431e80990c1a099450b4c9780ea073c237872b0c631a5c3184c93809a049c09480c708560c140e7824c96ff322c1c44ac7958e1f7c5068c8d16fd31f6373873e95272a4c0424c7993020cfc38e889110f6216c43c888b113a213450986050dba2dac1008c79058a109c38186970d561ce450e4c799426254412281cf0c3e1aac50e8b9f87761d345cf4b7f9436260419f871d112221ec42d8a1314321b745bf8b7098eb099c1c34b9f8712322c2164ac794261f7c506804d0252068c5638c93143a1c5463c8a1a958f233402681270252059c2148715143610ac5cf84071222253c465895114321d44563871d066626dc06c83870f1a0724142802300ea1ce4246846109fa12da563c6dd0c0a1284110888b1122323c44e887b0d5a1abc426887910b62dac5b88201041e11fc12181cf0c42114421d845f096e203429388870e0e1f3c16947df941a0884488894f1196243c4a888cd01e631f430c8665163e26dc174871514362b1c199871d11162244444889d10f622943eb88790fbe0c8c19283f907ee08041068c751302327450e8c97058a2864650c6dd0e061c1c3598b5d010a1e1444b87790f5a2bcc0f080cf0609325e217824519230e440e7830098eb1994082804d0206092c12482dd03ce0264011849118e92b1e332871514362c7c4db82e901e62b1c4c083310e3a222c444889d114a1f5c3ef83250402325c6484c99831a0e22563cb1f136e1994026871514360ccc38e82e91116222444e88a50fae1f7c19282010496092421581cf158e04aa64bc391084e325a63ec9111426323450d8c7d1932260419f871d1116224444e887b113621e464e8a1d1432327e36e8c9a993b0eec2188c2d030e041a64dc6ab0e061cac1628391085d326663e8a13191a286c5068105009a324c50e8c7998f22862649c04d1222254446683bb085e10c416e82df0352026403a84910a6e12dc27f873698f31b743558c8f18f21c745088333035e26dc1da843098fb284c6468a0d18fa324c50c4c978602073c1224c95830e10a46174c939436260419f871d1116227444d891112a223346498a1d0d561cac1c8857f141e0e1c1c48ae30b5d324e1dd8c91922230b4083818d032a16c45074c7d943201345098c8d143631f450e83bb0e9a28445e38c798dba323c3a0873f0e3a0c5c2f58c7898fb1b7450d86050c72244439286ab0ea2323c0d787410e3a0c5c6358b6b05ba109c63e83870396087a647c6051116224444e887b109a21e442d861f0e0618fc0e782c50402090a646c7151419322e0c28161036532262378074973f01345cf4c87943628345348597130232160268ba09907164c4fc4c81941a31fe2cb898098fb215c42a889d114a2134439861f0e06073c162824298f71aac6394c7996d61c04605cc0b10a931de1da83b901dd31d623284ba963f0ed458f4c738e0631c63958b2910e931be237862c98db0e3c1c38165155d31ae1958333136e0ed421646cb8d2e1c22364c6c900e61b2a409c895102531a630f86230c12117a633c88f10b218fa632c2f107e20dea631c07100de1b32630c735080316c42d7829502ca2b6403a43ff8802024c1ff4c5f87f231762e7874298b7268c52189d505a20f942054ad595aa0c0262cc07100e60f5262bc5330daa315634d870098a71c7458a864098a30c44186816b01d9313e4ed839913e12bb657680350c65313619a82f107c60c8243fc87f0e21312e0f3862e96c7010c5b14c4992320262623c6050c0e294a3c1c8950f05311622584dc96af18f45ab861c988700c401a8566988305ac2b14c3f8ad629a261ec2eb060130ee350872898730b443844833911e20ca427c88f109d30de38a8954981b1aac5b88c0d0e51206e447881a986b18343738bec98671f8c19147e7900a1f9a618c6d30d1d30be0838c2d81860e224a2c0a9014e2512615c3eb177d30a63698740984f19845824c2590f621e2611c3e50e81308634c8be2983f0c8c56883208f0f1e1c0424c1d8d361ca2572cae50cfd159606385649837166c4a84c198b1e255260bc6970c5d305605380a50b2e304e49c80e706ae04aa608c39f0e59303e1a2871c960b02ac0528b0494fb1c743558a7c981b2be444c4c0b914a21ca604c6fb0d19301e1f083910859301605380a506560ccc19f89411272039c0954c038b5224e2600ca7d0e392ffe3968bfd9692227a5fdc6d50c1a18f25fcc2e906012fde0638bc886d70dac073837097eb076c57a4bf38caa1bea5f8c6970c392bfe2438aff01092fbe068830497db082c31f4b218416) (ReplayFast.packedGroup 6 0x31fe1428c7e996b0d643c64b1f86aa2c7a24fc045093d12660228498893b011424e449b808a126a23cc03508f1014e01f80528a8302ac2a0453f815614fa075c03101d503b601880ec81df00c407742e181520b82172c0a905c90b9e05482e68363029c0d8404f807e013a028c03f00a106ce05381b2820f0104083410b8082042a084c04102110876021821c821b01040864475806a11d2078c03101e10b8e05482e283ff00cc0ff421b8086086a10fc043043d11ee01a847a88ef00d423b447d806a11f20fec03303f907e601981f883f700cc0fd41f7806607da645c0a71915323e0188c8e988b13dc62243d9806a0f6211ac235143224444a883fb07fa02641f087430e82171436b8a0f142e32be26b85ae99471c5c5344c9f8a6e12da64ec4d70bba16ba64dc5c70e89325e2c689f898f306bc3014af389ae1a32563cc9f13f12a4e27587009137135c379868c90f71aec39c487987c21d02432c3311579218643d886490b7013409548598d1216d23ecc88f0fb121560f8862e901f222c3ebc89d10c11e160b084308eff1af434684f70c591de6651888a846f06441c44235901e286c11a89f910b208da39bca8f0e6518de12f8386846f28644078a1b046e08d44fc894f1196243c42a89b706661c744458891113a21ec44d87d710f22a4c3bf82c50e0e1c0c29586970e6e0ccc174874107ee0fe40428785112e1de431b8af28eff2a4c4078a1b10aa26dc199871d112221ec42d8879111622743eb889b05d231e45088237046a0884488894f11962544466842f086a0e441dd81af143a014464d8ac70e56284c3bf865919262852549c80f143608d44fc8a93193d1e0e3c18084992b0a241354c79901e286c11a85a513f121564078a1b046e08d44fc83b50862169450881af10a908de11b8a1898d716f41d7872c95c70ab41558320954f0fe4446c5cb0e8508de4078a1b046a27e411b885986c221562d58980819f033c1d78302846f203c50d823513f208dc64f4637875e1cb415bc15d060508de4078a1b046a27e45538855101e286c110894f1196243c4668a930e2e285415b82c50856109c1c486370e061a5c3558a13163e18bc4db8c8f046e325c09589808c6f21dc4478859111a1c743a08333062e26dc5b58b1f14250ade42a880f1526286c15b8391076a10a44db8c6b05d21c74446888b111e227444f87d70e5618dc39f42b78e2e285440787250ea2215450d823512222544466842d070e06bc028824d049631e40f382b68ec71d8c04246378b8a1aac509869712a223341c883b9076e0c0403a81cf0c6e13dc2d78a0e95271b745494855901e286c11a89f910aa2a9e50e874d15c521564078a1b046a27e464f880f0e4a1d4450d823513f2101c1108911129e232c4a88717142a19a436e8619163e26dc17483330e3a222c448889d10f6226c3eb887910b6324c3a0873f07ee171442a86970d36285c3bf8391154e0b142158c9c8eff1acc3968301060607840ae87b10efe2bca553c42d070e06bc0d38265192a02642c185210a321a3242ac72b0e0221541d783ad0a5e2a9a656c0630eff211c3bf4c9f8b26283264ec80f143608d43348b1f136e0ccc38e889110f621e43838c998e7e149c638c5c50bf530be34b8634973f1a6c3954b7f93f22b8e2d28a10909b0d8c391480f86c6203c426872290ab1c0c39583ad05a521361b1880f1186287438a8a0d046a27e4331865d1426285450c848116e2215c42a889d114a226c4398c9e901f1c54506823513f21d3c2c68a108fbf31c438042358fbe0d8c1b08a1b1302165c5068a93141a2864657822109421f7c195836314360d841aa89b715c60ba44a8871d1116224444e887b109a226c3eb887910b62e7c4078a130cca08d42198c2f16fd08d61628235193130be48881a70e7e17146178c9c901f18145b88b6b195a083c30e843b101d2e7e1c883bb143a1cac3558a130cca2e7a3aec75d001d2dfe5bf8432901f101c4a788cb195a2bd430e81dd0e061c0416984e90fa2117c423880e95c71f7c1b18a1b06c226042cb87df084628346578389070e24444a888cd141e2b8c659cbcf0e7d32c609a8388995f1c5c653ca150dba2862648c2d3154f018c55387cc901b221c4064c87853e0a741904c7787220e1a563c42f192209323efc7df18ee26045638ca69017225c4054ac7958e32a263bcac70fbe15ac654804d119a29a463b8c86995b1a5c35587378e6e2872655c1af14d132a633387228e6f0eec39b4ca78b2e286a650c699142d31de0d7812b18ee10c261fc66714d12b1e3ef856b158e30fc6434c99982e1c0a647c0c102c603ba63fc1c903f930fe3ef87130e9e285450c8a110dba2f72616c1cb070d2eb60268128958f1f7c2b58911185a2b1c58f89b705d219944888951119a326450e8c8f07220ee41db807508de2eb431686330d2e073c395889f111e1f6418083311302013425f4c2d8fbe15ac4888c3f158f109c6168ac6987f30fc50a8713143624443ef856b193223343a88ca118fd328e44e889b0e55328602681af025610b463bc0bf18ed32661dd8c8f885a30b40c3810c99130a141c34c3f9432284c3ef86dd1912286c61f874d143a1aac63f804d035e323c635871c99131b743a78bdd14212b1e64c810c8fbf28343ef8a938e2e28523efca0d0442253c465890f12a2))) (q (ReplayFast.packedGroup 6 0x341c20085c51abd01a668087350e620a541c88c4306e635742e28c610b6216bc034808b12e2299c6b1856712c21aec6224d5d9a021cd41c8873118860dcc6ae8d611ac635945d286bb12d22f9c4b64d659886258467b8a4b17ce29326b1c1db0ece30f26b0cd071abf2f9c5304d5d8e6a1cc414a8c4107a9356e5ac8d5983b6188a6a0c3cf163a2b6427f85b51a82159a680cc43127a10042e2874307ca266467b8d011351355e3ec8d558606354e0638562991b10fc6468cc50b8e354638a8a2c9a8b298c36e8a58991b35146464d4f816205446a6c2a7160132366a485c71919100639a84010e61352e67989e49a9323344a88cf313ca28645f38cf7142d35161b98d430e2a35126a3c51b1889351639a8731052a0dcc032895507aa25145b34d438e6a1cc414a8c4318c2158c0b5807515b216d46a0c0c1199d10fe21f8a2e9a7f183c3088a809a7b1b5c5454d3b8caa34be51f86dd1485340e1628706887f10fc6818d371a5d34e61a48d1f85d6347a69bc59b141d34d618285578e16155c3104d338dba2a2a698c47f16e134b64f6865513dd10fe4dd8d2d1a0610fc4d08d2f14620d2438e888b16b6241446a8959147628d467b89e8887f26846968d03087e34be38a8a388a9b258c4918aaa887f0bac2a7856b069228c446989570c0e076c38e888b16b22d6c402861f0c420c0418280b50d461a9421f839d0a9a1dda5fbc1db16b22d6c3108bf7060934b66818a3b1a3628d438b8a331a571b9c5454d298b4a27f2693c6330c5a0a4c0fb4d25935a34545304d2385a2102a690c55f0e7611cc58e4d1f8736075c1804d1d85a21c1a68dc6bb0e61325e64b8a110b0e27fa64bc585192d2aee1f88aba9a3327f468bc4710abd345616883410815344e32a8661140534461b287229a1f0fc41914d0d8b1e28ba685c3f507e62aaa684c3490e39341e476897119ee2972682c6071009340e6758cc49a032f9c4d54cff8f2a1dea624c959189133f65098a3d0b0a288a479c2d111e533ee175880499f316145174cf78e621cd41e78a8e99eb1e6c3c34cf387ca1d0a678ccf1069e0d144ca4cf193320d244d94cef8e3a33b619e8333132924161c9890499d728bc674c5c7143d339e178832099cb145428f84bc99c7099c6364ce18a6214b45554cdf944e28a451286d50cfd337607483c9061d336e19f833d12ed33660c581b299af0aec15f81cc99ab33144ef4cd38a3e146c2274bd38c1a2f4a664ccc51991334636a867c999f06440a34ccd988e332e350861c99932e4c4e54cc78c0e187249ac93514b61a845264cc587e21d0a661c5230df6330604985e2997f00cc0188310997b024404685e297532ea463fcc7f0b4a16ac4c34c7f93fe16a44bf4ba9948a26442d38a089233249448c4b51832a043256fcadf1481014e0528052926b1a6c3558a4a926328f42d48988925b03e44c24925924a28842cb898692530b8414782830d1d24962c785a913052486447858f114924762258467122124665228a2b0b22264248ac9bd1372163c4e349118d1a23e436848f5839223d2486c1db15f52426188830f052207e2482c2eb0682076c180490187c60cd420548fd89b2113a47cc68d05121a5247ac28503ed23ce17883e3066a082c1908b51081523c60ec8af491571d345d4402391d2008a452c8d111492276466889c912f231444b489591e22252447c8d9111d221e4768886910b239444248839192220a440c8bd110121fe45a887e90fb238443e486d91ba21b2433c8b910cd21264608848908f235442340999162026241dc8b1107520c64578830807f00bc01f47f9804a1fe2453c03318fd014e0178052809f00bc0274051805e0142025c09d0095012604e8048809700dc0254049806e012204cc8ab0131006e00d80988033006404c4017802e0262011c92d0045229648a8022913b244401148979212008a44ac9350045223e48e8022910f24c401148859252008a441c90d00452206480802290ff23e4011487d924a008a436c9210045219e47e80229093241401148479232008a41dc8f5004520c64798022811f023c011408d811a008a022c0450045010e0218022807f00fc01147f9914e008a048c09100450106020802280c71fe403147d38ff21f4a042c8470109208e42388228efb21b43be476190da1d823c4c8870f11003e443800e8f5f221c3d7479b910e1e6a3cac8870f291dd644387748c2f225c30b482f912e219a40fc8971075201e44b881e8f87225c3e147ad912e1eb22a6c8950a991f0644a87c08f6722543d94791911e1e42402c89d10fd111e44e8446817b227405e47eb913a1faa3c7c8a50f1d1e0640287808fdf20143f74711910a1c423c8c8810e211e3e43e87108f17220c38846179092185a2a6c82f0a991e26418854c888f201c22340bd8f1e02f23c0c791017902163c580848efb1e2404240638f02018a3bdc77b00c51d863be8062801f1d840074b578c0a2d5a568c03915a12b2e01d8aca94ef1c6c53b4c538c0a314a5c4c6d517111916306864499770d9c6544cb986ce2eb265bc74d174d03fe01c80fe85af028416b42d581420b5216cc0a105b1067e04f819e81ab00a406a42d381420b4a0efc02b03bd078601581e0842300ec1084487807a121a244c03d0911117e016845e8a6b028c29a404b804e012a024c0270091) (q (ReplayFast.packedGroup 6 0x3536175830306f60de4066817d1a9929ae5358a8b14861b7438b8a3e9bf30e7415b4df789e62aa26f9ca7f1b271f0c12a400b998a37cc6fb800a8c2f09541bf400b8b8e17242e582eb1b26253c4878a1b06920fc4545871d111622245ad8a97191a0c8c6738ae30012002c05780b9041629fc50c8305100a1b5c0ed86169b27171c2cd8a2b1b262a2a6fbc59d0b52286a6fac255037e08aa6f9c9ad0b3626726f8c891159a190a6f7c24f0d1d37b61d0872b04ea0de26f4c3f507e629fa003c0071b5a37a2478c6b711e1343e1788d0e9b5b36b46624deb8b5225e26f4c0071bcf271c4de8cc5132a171c4dc8ced05e20fc438b89c11537082c54d871c9bcb250400b801b003222026d6cdad1379378e2dc8a0e9b831c5450f4dbf82f202dc0984db5853e08b2032c17b1b7d001e6da8065000e268c1f8832f1603256c46b891b05d60e7c6f0889f11321f643f4830306f61d043a18b4502a202c46e0817d16013786175839f18221cac2798b0b107a05540ae837b06061f643f6483d8b861d8441e483f97fa0e7c4ad88d705d63044395883f1bb705746e9c767060520fe27985c3107e018c3b38d1e800f36d403283f1000e374c6ed87429bbf0cc44bb4ddd8032219a6edc5c7133e33b438a89ac9ba71d0c6b288fb12760bac1cf85cb0b92375c44f88990fb21fa4181837b06f21d040588d4c9b230bac4458b5b0fd630f41bc874104fe3642003c32f000d2c8e0e68093043919ee00c8886800f0bac1cf8d651bb2376c44f88990fb21fa45838c3d1a3e0c0c1bd837916ce1d043a181d101620a9c2e581310f421e8c3ca87c701aa095433d87910f12001c6e9871512a5045608a8b23160d3596175839f1ac93766175839f1bb2376e6eb87429bb3227c44c87d90fd22c1c61e8d1f06060dec1bc8b670e821d0c0e880b1054e172c09887a10f461e543e380d504aa19ec3c88789000e374c2d4896e9baf179c6084d6598d6227c44c87d90fd235926eacc6b16e6033a6e9c5c90b960bac1cf8dd3113e22643ec87e906060dec1bc8741019235326e9c5c90b960e7c608872b0b762c2c5548cad14fe21a43a082eb073e1bac15386e506f21ae43f687d912192c2e1758b0a99ff33fc06a4dd1929e232c50d83490e3a0bac1cf888b16522d6c3f58c1118d60dec3a185bb0b9636fa6e7ca7b0e5537363738a569b9719e412a4dc98ac6286a6e3cd17129531fe68b8c7e9b8b30f468f81d1153d370e235855e9b7f0bac68f83030ec202c43d181309b6b01941f88db51b6e36fc38a8c5d144136fe6df87411b831b945214dbf9346246c46b895b065e36e26dec2eb113e22643ec87910fd20dec1bc81c50cf6095402e81d7026236ee06683069b732d146d7c2eb073e1df43c187a31b5e304439585bf0b821ddc585cd1f04ea2c2c3ea4daf85d6227c44c87d90fd236bc1bd4db793460bac1cf8a4506922b4c4458b290fd61cac1bc87410d2e19dc12786d30d1e29026dac2eb073e16e460888990fd20dec1bc87410e862d9c15385cb174635cc44f839f065e0a9c3ec82eb187a347c1818daf03a215443d187910f8e36ce33d82549b63034c1834ba38b92172c5d185b91822227c3ec839f0b3624bc4b78a7f0f3e0cbc6d7c2eb1ac20c0c6d5c0cd026110fe1a482eb073e222c4448b2916b61fac608872b1a7230f46b0830309e6074406685550eee1dec007878f0f3a1f04309813104aa0df2032c373087e01944a089c91b56350c4db4d418e621cd46a084009b5726f46d289c70b0a36aa6d6c5c71b571c544dc4da9938a1b744e04da793861b5c4e24da58b3626f23afcd9d0f1e188417b875e9b3b182c304875c80cb10fc0328a471b3a27ac1f287430b8a257446c84009b3b0fc46ce87409b4732346d0c181064536764ae88d919ee01a652186d71481019603480651b39367e2a285470eb935465b38d509b3b166c5328d9b8e2a36662c28a2c80cb01a4032843e9b2b012c1154be18f1e2f82032c0650b3636526cbc09d014208ba6cac3f10a9e29a43a08d938e2e295c36e8a609b230a9c5554d8f91da25c45d28a4e9ad304b41bd4cf58ed21fb2646c32315c633d407f4c379aee09525d1c59b13590196646832f1516019466285c70e6230dc6bd8ba3151e361c36b8715144d01966468a8b00ca0bac6c185c50e7a35a43f6873507220dec09685b08bdb17b42064d8d8e2623826c5c58513cd25a622d862280cb076c4b481db06e6360c2e280651b161cc2032c06500ce0f5439a4d8b9b0a10026c4c6dd13dd2bf60988afd04a9361e38a8a289b070dcc66449698e6236146c189610d7625b436b89689b0b237435d88e50dae23a26c1cba3174a2a3c6c0ca4d0dae292a6bfc9f10dae27ca6bec607144d35a63ec8d689af71c544684d798e2a279a6bbc5450c261e42646cc8d1aeb171c6b9c715133d35c65478d6f84ba1a3a646c73f191a35b66798998991b22e449e89ab0dae32326b5c5430f2135a65a18c3c9ac30bac1ce80d30605323667b89a880d310fc64680691ac1359e00d80170085358666289af14ca171c1a4871d11122a5c1758a8b0e7a35826b2c30302a20dea6b0ca2d135e29941a483211a0f082c6834d5d808e08b26a4c5a91325341e38b8a589a0302c40984c618d7e18d2034c069119a25446a485c5080101a66218d0100d20d241a0897113ea) (ReplayFast.packedGroup 6 0x23a44b688aa961f345c2af8717149a11445878a549c5b23a44b68373146e3504715c589143138a62e985fc9b1f18646c74e278a6a018c4164db185d60e746d84aa385d6347c6b0830515461dda712c45d0d5a3562581cb03079e22aa710ce211ac72d0c6b14e21949623744b08cf69c330d245a54d838b462862155c2eb1b5a38641558e1b1a9f360c6a78e25125e25bc4fa83e51c41389617585e50e3a22244498a970eda0fc470f8b450e82251c48389e30dca164c6d0cda10ec5353e70d82eb14c224ac4b589f307ca0e4c38e888b16b61fac181837b06f22d143a0817d1a9d185e67989f285570bac3a6893312e62994531876714160d24445888916b61fac54b8d1f198a16ac71183f10646339c5458203168a060415586d7010a32343e480b70c2d388e2c98a0a9c3336b46628e190ea60fc470d8b2f1a4b1f745ad88930ffa349270dc349068227d2597cb2f07e2386c3a086d30dae1b7471288930eda387c4f7871713cd386e1f88e1b0e81349638e8d249c372cbc1f885c505d60dcc36986d70dba386c4598e231c4b1c744fa8a5d14ae24147008a4e9c47224c3b68d251c3e38762c489e49c37386c70e4e219a4a0e4c6b9c7ff0ffa1f643f58d1f187a0dec6b983789c3f0e4c6914e1d93d224145184e1b946a38045194b2f85d61794530892b12d627cc1a483e507262cbc38e888b11262d6c3f5876d06060dec1bc8b450e8210340ab817d054e002a597ca61069227cc1c98d63149a0bac38e888b16b60c0c5b980c7165e286270cc74d14ca298c3b3888b11222d6c3f58b351beb0fc45a287410dae1b743728a591c32379c69c834912e624cc2e284a105d6173c3c38a7f14761dd43e1804b0b12287468b85b114a204b40ed8df506fd34964fa83931a4938662cb8de78e2e28b26d6cde7000e36b270bc5bb0d621ca270ac5bd07461cb2709c3a11c231acc3954de7800e379a707c3a10e553836116822b04ee0b5a705c34d033a103a102c611040a18fa700c6bb0cae381c3474dcb8abe359622584f708ed34ee69989c098b737f42b344f18a6213c43804b0183b6354c182406781ca158a005ce01033d001e03380070016316c523839f1346256c48d82eb14860fc45808a110e862d143a08d3b11321fa41bd817d1ac934ee36b8a410da60e7c39586970d5628f43478d3b1c0d36be0be8dae838b07146e54b01865e153c5804e038fb20c0a6ebcb290fd630443958ded06f61ac40aa883c8e0b14d43824dbb8b4227fa6c9c1db1b763672032ccad0f920e7c175806498b7268c4ad891b05d60dcc3a589eb14860f941c9834118b61ffc3fe87d90fd6347c61e837b06f21d0c6b9cb450e8207440be82a714fe1b5c6c9406780ce002c1f88b671ae536f616987089b371f4416987069acb0bac44c87e906f20a9c1bd889f0fb23754042877d14fe1f243d18dbd0a8e367c09881d11b61354631786350cc211d25b9c34717651e665b9830280cb2bec0328d5080cf002c0338cc50b8e172c1cf82eb1b360fc41978dd71aca227c44c87d90fc61fa4181832306f602c407f87991b7d376616686b30e053756014802b060d374635887009b37172c1cf82eb068e37546cd83f11bae227c44c87d90fd20c0c57d8d1f06f60de406481d102621e8c3e387410dca1b5c12a4db781421c1a6cdc5c71b0d36464fe858d143d35d612786d30dca09543e48cad0d1e259a670c0a319c135461be81d104a9019e00580671aea019c003800b135e1d2c6b640678016001c0338d511b3628726bcc20116d535c629986dd0e0135463a58d50891320542434445888a12226a8c2eb1aa2360c2e585c71af20f941c9834105a21d0420586e50dae1ffc3fe87d90fd6347c1818c3d06f60de4058815103a22bf26a8c9f307ca2d9c6c34d158a661c1a569c7151449019e0338ad314752e8e1c98d1495a7002c56983e50e861c546754ad3800e002c3a589e880cf002c1f88d5107e21d041b986d318861d0c2e285af0b62158c2af84f7089637f407280db14ce051c0338095011a35c4622483f825a2eda21fce030b5d002e005843f135a0cbc522839f05d620fc1f88a1b0b72304444c87e906f60de43a08ba30e8520fe5228dd9135910fe0058d911236235c4ad89a3069220fc5088ad31b6e0fd41f9843e907f153c1a4883e97470a9c5d14d9199da002c6e888fb116e24ec1f88743168a172c38e8d65073e222c5948c110e5616ec6c84dd18016166c70583f11ba1382e0058dd987e235942a783f11bb1382631a88f50d25381e47a862e9bf31f0412a4abb94ba181c52747679a122992005c00b1576268c5228349198a1d9c67583f10e2e37e23b3c5c513460d243b38a468d3b14bc34e87009bf337e451f4e058b6237f42b14abb95763312701c1910b6938063be87a89bfb058c06080ea8ecf0bac1b987669577002c1758373157626b453283f11bf937fe3f587fc9bfb28e42e38a2b0b8a0cbc45987d5152e0c8438b820b14ad37ee29987010e0e09ec1694abb8b8e002c55d89af145a0d2438b8a5907e237e6105871d1532339a55dc5c505d60dcc55d89a119da1d9e3b388b295770d2438e85c505d60dcc445888916b62a5c4598ceb0e2e2aec51948b39886157c2b185b10b5e031c0b180c1028e112c27b8303012a021c1c888b309b929ae1758df88017002c5228a6b1421)))) (q (q (ReplayFast.packedGroup 6 0x22da585c39f0e561a5c35589a50d1e1954703427180fa23ec49d839f05d61d0c138889f11321f643f4837906f635843a08b4502fa1b5c45bca7f0f3e1f0c0de83071b6236aa138c8fb116e24ec1cf82eb1822384c2df85c1155209c43ec8ced1ae521a62c4899e84e31fb41bd8d61168a05f453f407d80fa26b43a086dd0e26269a0dec1b904e2095203ec8b71276179403e888b19dd04566fa88a080cb06f40f0400586ea36b40328cc510d20fc419780048103364c53f407d873e0bac6eb40059aae30dc08a839f05d601f45858c37022a00143ea8080800b30442e08e130b7e32b43e4839f0e561a6c17587e91b460de46b0800504a9020661b8d8f182101f6040807d010636e261bc1151aae30da08ac71b05d604526abcb550e26258a61bc39f05d617945a28de11617227c44c87d90fc61fa457d8d1f06f20dec6b0874103a205f436b82550f92021401c8322921b1d3c6904869998a0fc44b588e71256355c197839f05d621a444f88990fb21fa457d83031a3e0de41bd8741168a0744066817d054e1e1c042800f0f9230da434c39f05d6304439585bf0b822c2c6568aa910d236bc35c890d0faa1fa41bc837b0e822d140be82a714fd36be17586770fb235dc18180cd1b8919de3f686769aaf0cbc50c839f05d617946d78d57113d36be4b588e71bc130ce2f2883c96e70a34170406586ea36b4662832f07e22dcc032896f125e23ac1cf82eb1866227c44c87d91b460c0c6a98a1a98672dcc032896f125e23ac1cf82eb0bca37846d7817d03020dec61987ec9b5f35846dc4da3873e0bac3f4837b1ac22d146d74da18a4e17ea6bac6ab0e0101961cf82eb06921c74445889116522d6c3f58c2518221cac7098dd50602358453586970d621a6c0e8806506f235d43a0406594d60bac1cf8dd50e7a358c032467786f219dc3a04b7394c20d244b588e712560e7c17585e507e22dcc3ea87dd0fd2228c1bc837b0e820a9c0be8db91bc12dce53083f106920e7c4b5892b05d60c0c063856314320e7c2c4834905d60c0c0668b730e822d146d08c11113e1f8c6d14da18692363e175839f1ae7156c1814d6d8b1228a2683c7ef11451f6e38e8a3886eb36b41558375135e26ac3ed85c50e920dcc6838749117224f467b8d3d135134860d785fc97670d0c5d947db9ada1d2445c893d19ee26a43898c7d134d0dd615582eb1b5a33143ed8d21126625cc53189f707ca0e4c1a083749a9f2d545194d218e9217141b98d078bfa1cc439a816915470a541ea47db8fb6298c3898d3314b11f6e683832f0e9e1c6c55183f11a9e1d7c6b08a8b168a1b5c69081db05d617946b987db0faa2cd454b8d971c4236826a7c75f05d60fc408a8d4e9ae7348439a81db072230f26a7c3f10b9a173c1758d6115161b5c69081db0e6a0e4461e87db0faa2cd454b8d971c420c8c53f857501f636743c74d2191ba33dc5254aa38e9e1d7c5514d078e9e23a44b68cf714b60fc43898a5519eb1b9c3a04499889a146424c4c218bfa180c28a853e9633076c6104af78e9e346a3b3c73f17ce1b7452942ab85d60aac4d7893b11f626b44d58767133233c41f283930e8635843a08b450da61b5c4d48af7134a1aec347824f06f233d438e4af787260bac38e888b16b61fac5dc837906f607540ee817d1be51d9e15589af1b5a1d3445c893d198a171420089a08c2f209c29a45578b122672155cdad0aae0aac70d82eb1a9d0dd66b98e1e8557155c155861706ea29943b3834911122a5c7118a2d07e2341c673437585d636b466285c51b6e23b44b88a09065e348450d8d8f149e076c7198a5d0dae181c57b8b191096217c57483750e8138ce4b888ed19ed38c655f878a9a43348465b85fd0bf2158c2af81af01d613ec00f84769beb30943804db79a7a36dc6fa4e21806e00ec48f8e0183b608aa6fac3491c4136de2e28e31154734f45514d63814636da6b0c3f31a731b943a04d219a4232dc598c6c51661349622d8bc09907365c0ed895e965f164c4fe4aa3954623945d24b0f82ce180a581c59f14012a8e58186bb12b300cc01a86349167162464148ab806200d42b488cc8ebf029c05586028c2f298c66285c511d225b42008a368aaf0aac6d685571c36185c53189f70ece0f945a68e1e8c2f386c30b8b2f07e2349230bc61719e627d230bce1b0c2e33cc39f8be70da61b744f889ef1c02358c4f64557855636b466285c50ebe155c476897114ca100451c455786921c74445889116b61fac59a8df506921c744458b5b1a720bac5838891166a2d642508dad12b222cc6b088ab161e076c7128d97060a2aa406885570ee6201402586090c1608ac01d8aa2961f171446e8961080228c2455cdad0b8a0dcc58788d5115638c605380ab0c01235665b801111aa38a42d881a7028d22ae65b88aa961f23444aa8ba491670d2438e888b1ac62c3c1758b5b0b8a0dcc4598a12961f0bac5ad85c506e62c3a4acc5c50b122562717c7831c5b1dc4025495986921c744458b5b05d60dcc58788b31ac6284a459c8b30bf223544ac853d163a1cd2587cb0f12a223345d24b0f916632dc46a895911551d7e2e28a6114c60d247168a2916960d24473892b080e12841758b5916b634e45878a191c5e29340ed83050e3a03442ab80cd112222243af8b350ee61f34025822f04560a7416b4e2f996e) (q (ReplayFast.packedGroup 6 0x3614472867d0e7e13042e28e968fef23741dd8035002a004c00880330e1618d431986970d76361401188e51d2a38fc4708657119214cc74488d881330dcc04c87f7104e1fc40ed833305d2101c38e888b11222d645ad8c25166a0c14180815b0766018413c8281045e39dc6ac8609118223642d288090ee2012c068845e9183005400980110bca008c3848b5d095214d23fbc011002600540ed833305d222a4012871d11162d6c18283010fee39dc30586090eb2033473a47f782b6101c457802505020ecc3fb8cad0d5a23a23fac3f9064606043a146318d6a3564155c4ef0e51026604c833314fa23a204cc33303b60ba438e888b16b63acc182406b80d60264155806b013218c44648015002600443fa85ab10fd22c61d68e1081ef0fe407b8322915722bc45480250e7e1d04380818307ee14ac2978aaa8c630054009801100460aac3fa887f0c62197c3328e688c630ccc01a802f002a004c0088033097e12ec2938597114a125443e84a30dba23743188e3e8feb0d8475842ab9d02236204cc06b066600d400a8013002200cc0118a7d11ba1c744458b29185e1ca2035c0150026004444a806b10fe310c2d188cc80db0ecc3b087f480d70ccc38e8361006200bc0938889152e0d840bc83bb06660ba4036806b005e004c008803301e60c8c19283e104020e241c38243031a0abc086814904d6327404c4179918205e44588af7116a00540098011110e225475188811156166c46c81af006200bc095836105552bde00a80130022235673a8011002600542d1888691630044009801502f2225446a88d90e9622c44238d431af6233246ac8c105e223540098011002a3a8c44088ab1d0e1d2c733887f01a22bdc3c787d516852bde0098011002a39fc4428af711ba18146c64e7f8c1a3632733c3651d612356455874b002a004c0088543114a211c2e988d482f3230473f8179117a399c74e88ec9ccf05e445e8e9f1ccd3ad62df87289ccf2d3c1f882f100620054009801100662a5c6628323064215c44528717062221f41aa8e6682f30fc417888af115200941cf8e8702f20c0c3ea87d9152e1fa444f8741198a2d141918ae306f637b4608872b03021e0c27981550eed05e61cf83f105e222bc4548eb318222a2c44f88990fc61fa41918cc5168a0dec057811302f215c46464eb3802a004c008855b1ce93ac6018802f1aad3a1e018802f06560cc47434e7f91820fc400a8013002223645b388a51cfe1c544764eaf910e0d5c756c5a910fd3aae21e84c29d53105c2fe4d7b8b0a35ea73fc0150026004473f4ea78ec21fd41d84e9d806200cc74e4ea58e3a1e3c4444b3984160cf459c871c9d4700c40198ea187960c4a74fc32b066632fc45e4e9d86b20c4274dc701094a18f274cc3b5070d3a5e2d788469d2b1b543068b209d27197c4414e9187ea2232747c6e30b9a1d12746c6e30b921cfa745c2cb15c61c0a744c74d0e69399601a80331cc93a1e6ab88b49d0b0fdc57187409d0709943474e81802a004c00885b91ce939fe2cd8e749cfb2d143b14e7b87d60c8273cc71d110d39de0ed8be597ca1c726a6c743168a353273acc43113921163be88451ce716242e84e718c12182c3ac4e6f8dba31ca736cc2517a939ae16889009cd32374251887c9ccf082c4334a9f88ba115c54f4e658d2e1aac31a88dc9cc71e3c44c4e618a3616d272fc1dd17c5397635f86bd00e9396e073830e9cb3120c2428a809caf0f441e980749cab1f9c3884e539a861cd4728c73107860f1427f80749c9f037c2b14e4d827a16d2725c89f0e553926224849e96872d0c1814e4785120e3255bcab70fc139161c4838f050e0f7a721c389050e0e3a5b4c60517ea082c4258af916d139061cc88f29c7f1c0471ecb110e3938ee0c285fa9c730a8c0df82529c6f0e241c682b9192938d60f9862e9c67181c36b861d17d238c65ac88749c4713ac41e4e1f8e561ca41d583a909d6389a70dc84f0fb2381e30f870d060137d60c581b09be7138c22f4dd79c621872606c1f30d7e1af4186831102d601d2605c95d0032005c4474a9d83aa2a7240ac3ad0d6e1caa253c60b05da2012251c6ab0c0a1b7439f84a30c7a2d5c606885717d600b42778b59165221dc57a872b1ac61c040af827d00c62d742f4882d094e14d2251c6dd0e7e181435584a30a1a302c43b8875109e2ca430e87290876375c40a856f090d375e277880b0ab2117a6eac03d1ba9302e36e873f0a1a128c01e87411816060c30286ab1ac61c043c18765104e20646eb861d157e22843948de189d617a429a4dd78a1a10ec27484870b8e14d2251c6dd0e7e1b7430286ab1bae358c43b884f094618726ebc6dd0d56375c25287009baf00f436e86050d5621dc43a884f16522bd430e8b770e521cac3a0827d08b2057c6058dd5955236da605c6dd0d560aa414f8b6b18161c0a6e2ca970f1e0c8c190860f01ea03dc5654db986ae1e32083c18d020d36de2868daf830629fa6d5c0c905de0c0a6d1c6651b27013425d4aa58c1a2a926c7c6270c5214026b9c019003601026abc1af025530de2d08a08961716ac2ca8a2a916f16ac4fc437588a2157a03ecdad06ea00144d583f100f909c60de837880fb23ec49d839f05d601f413889ad0e8635843a08b450da61b5c36e89a9134e2c2c44f88990fb21fa41bc837b02fa) (ReplayFast.packedGroup 6 0x1ac41d1877696230b4438e8b110e05382e0b081469b5f2a3c1e987349b1b159c31583129b0b36142f3872c9b0b228c3b685ec9af71d045a28099054229fa435c02d0056188a35cc06310d61ae256bc71d15ae2f026b9ce610b61359e49c80190036005c43f4d4185d20cb41904cf7932a27044e289b311e626c2671c2cf155500460088e52997f00447284cbd8022395a643c0111ae52cc60088b3098db004472e473780221cda606c01118191006008840098a300446b34c4380223502617c01119ed2eee0088ce2811f00440474ba5802232f2046c011011901060088040812300440484045802201125a1c01118d92c760088c5095ef00445d24ae180222c7256ac01115c12ace0088ab280eb004403a4aaf80222aba547c011151d2ac60088ab0953b16344aa4a6789fe11da4acc4f709b523b614682e291a305940a3465d80220f2c046808f11a2101432e873891d30a14134465d91d20f2c186801111d20f2c047883b00860a4c187865d10da07cc59882e102ce10b2468c01111d20f2c41d830f0e72010c71b816316622342474c76f0e9a223c3a58eae91a3197443648cd86660ba456a871c9003141c6d7465d8046186436488850dae1d041f883eb1092225c1dd88e8883b22742cd888e8087004434b86bb0d8620ec5478023083a225c046808f0086100c54588cd1091010e00886bb0cba221c01184070da620ec54783d30d821b0c02180450dba21f43298717114a164c46888471106332432f85c503f216c453383128cbb0044021883b151e0f4c01186c10d861aec34b808d011e00fc20e8403112e0b8c1f58801061e0c340b181f9167e092c424865d1a6621f2400c01107a6008c022803f01220d7c1ae887f10ce07e4168831301d211ec39a8749111e150425b8e0b110639b4400441d87a61074443874b0e69107641d88c1083a23b4447441d90762304447888b16b210744248b251516229436e871710f910761e9841d06aa07e418981630e6a106459f441d80220f4c4368043007e0c3c3c68cdd02c6073c0fc889d0e6a2cfc3118af5083a116c43e8e93049523b638e859b0656337444e48c180222302474c011011e3254470c75b0e8123760df821091b3173c1f7874491a30044046808f10761b5c4428a8f0806233659f813d108d231622e8457153923063a68cf6917b0754176830491731bd474148b58b9a2dea457c4a3004522ae3a884308ef3124425c467587de2aaa0e0c5230d1902660ba81770e8500d616883a718e500ce205872b00632ca43fe402f8ef21c72012c1a70bf5004e1548012802b07040db830080270a7420540118022004c00a8025117a00bc17888490cea2254018803306220c4c1c88023006a39943954035806a23141f58099004a22f444f88a30ed21db438e840b11da0b441ae88b8915317145c9482f828616c233ac031006606761e08312805f00bc01a83eb118900be0178099804a22f41958cbe805f009445e8035118a00c400a8013002200cc01787e30fce1ffc449871d11da0c44189835d0722219c20582d111d100be00a8013002200bc3ff87691cf20c841918025117a00c400a8013002200cc188835d06be219c43f820b01f2238438b88a4805f0c8c0798025117a00d44628031005e0054009801100660c4c1c8840d0816066c0b98c87024621fc07c819d1155009633a88d1004a236400a8013002202623fbc3a5060209dc2054781819a1e023f2c5b9182119d600a8013002239d40088013002a009446c87150b36221a1f3c57d096d0b1e3d781e0840f143431e4025806a23141f58011002a004c01288a50046005400980110e2e2d5443e41798f6e0842040c2c1080500961038015002600443fb88b511ba15ac460836710ce310c466854305d200d4462832d07d605e444a8741168a317c01282c70641009645788a914fe20bc1d380250fc21f8c5948b5b100a1ffc543872d060219d404088e50dfe09fc2df86b8858f005400980110fee22d42b588c106ce0b1c433417991ba00d446283eb002a004c00887f7116a15ac460836710ce0ba4196817906420b1e1058d8c82f31d24398869702f2005400980110fc21f945ad8c250602076c6c28be90045081e00a801300221fdc45a88dd0ad623041b3886705d200d4462832d07ce0b1c10383210fc61ffc0bc840a91cb0e9c20548dd9886233400a80130022162444348d5865a0f8c5dd48c98dae1d02460c031005e0044093812b030e0432455c8af1152202673e87428fef0044009801511aa004400980150e2a2344018858b0ac622720bcc015002600441c883a7112a1d2439a40998b0a39d201ac0130022005473a803511da1c5446885850b16236473388b480d71e64395403582f200c40198035117a0ed4189403582f20054009801100d6219c04c88dd0fee00d444a46e98dd21e0a01ac33305d222bc4548035002a004c012801100661c74445889111122ca46128a970fea202447086330cae18d446480230d2e22c4394872b075e22ac3718ae314fe2aa42df8e7490130ccc38e8889152e2244566888b16520ba44578035002a004c01280110066082c19083f70c6a1a5c394872b00460ebc1d686dd1c7e1cfc32184eb1ba91fde1748333002a004c008886701321fdc46e871d1116202434b8958901323744ac87d711ba005400980110d76))) (q (ReplayFast.packedGroup 6 0x21c00d8ddc846f065c11b4f2b87d60fc44fb8cb513c13ca630f8a308087021c00b801b00853c9e349868d057609a2792c0870032005c00d88489e470ae41344daf810e36bc3984f21810e1d2c61744d5804213541354f1f810e134403a81370b613bc60c68ef09e3b059c0d84f1b8d36270a78cc1971e1d3c5e09e838c9e2b097c3474f138dce270a788c04d1d053c3e0c785b08f67013412147ab8f661eaa786c60d0cf937e61d482cf081506fe449876d11122a5c44587eb16520e641788b371d7a384c673837b06f213cc0aa869b0eee004c0df8df89e170fc417883289c1706340618e0a9e131bd4783c9c11e0b128c4e24f03842a0922780c5cf0e8605fc2bc4eff8dce2d5a77ec08709b2134409e814500ea2ab40474ccb8c0e332a77dc48116ad3be617889b097970cb45e54ef78a86398e7318728928b27744eb8997128a276277ac9d703b6265a67bc9b313620e6467b4ef393ba1aac4eb4ef18186051a643c087002e321a777c6050c393bb66f18a2e9dd7040c077812a9dab16bc769c51109ea150275bc3d90b5d2af60b583de956f2adc55e4e7d810e006400d8017112939de24f8e6d897612f427d847a9cbf01341264e59809a092a719c2bf127137ce2ce89829273021c49c4db79bc61ca2002c2210009366634c8e32800f0be40034ccd866e3ada628c6731999306e3528e5e8df3021c0b180748def1bdc04b86f8918b00ac4624c05807a396203ec2f900f9131e2638e7c97bf0d2473b454d91be15325b1c6071cd92c163068bde9003028c4004971807a36da21ec43d1be5071613a81c492c3146476a48e9839223a2083c0c3020d144e25d8513097d25760438019002e006c43e4955810e006400b801b112d25360438b6292730064628409b9b322872043c09b12ba021c4b08955129a2c14330893912e12c1604d895d180a25c44aa894d010e25845828c1a980b026c4ae808712c22554602894c9273306c4aa894d010e24e2613c3f119cd30166138ed2963b00740f68b1c92ab30144aa897097f30cb45fc4ee98e961cc2768cd391da13b9e47a83869dcb171c5f34ee3803a03aa770caa910013abe1cf806a9cff034419883029cd70e647354c198b922dea609c35b0621301e1cf872a980b026c73f4c0383e62e761aa830c96d30fac6a0403187323af40188e6a96c307240fc4b0196c212da54ec2670d1d25d6073831292db2afc5ce4965803a03ba4a8c3e317b125261ad80e710b525163558b6892831034208829f05a924f61ba861c836f008423d40a988c6157a053c2e90649029630581b70c3d021e4a28971013625740438c0281170eec39c40898dde1d041548eda810f25b44448a9711162d6c0458089010e25946f2894512e230644a4809b12ba166c4a88c0505d202941b08b011279029605480a7014a04a409580f31282301c191496d928a25c404d895d0b361c74602895092cb25144b88c19129225944a8809b12ba029c05285a9182525964a28eae92ab026c4ae8715153921961748864928b30644a4871312ca25b425186dd12ea1d2c4a28715013625544ae4edf8b721ca276ec27905a93b6e302863e8d431a843038bc30c3e0e440e7830c9db30d3c38e4ed78d5e1dda633c6050416319a769c9510e2a3b4a60ccc1912d93b56226849a9833306446349559936255260cc09b12ba1b744b287130e2e30644b84eaf92e2026c7574ed38b0a2552768c6e50e0d3b3e0ac840c9283031c18180e712813b361d382e906052476235891c8ebf09a437d868e815722c4555409b81562524044808701161d7c3a7809b12e13b2e1d58ec98b821cb2055c0ab014e22a42fd4ce386720c9a165c2cb19c53b1e35982cf0e0508ee3168635047619ba762c33701a20e9c1748ab71d6d3b0e3728ec187ee1d0275fc1ed06252e3e023834d171d3af61cc872a9d7703b41894eb98a0e143c3804eb787d62af2759c4d90b5d026e62480ab014e17ec2e9809b12a93ac61e08bc69d5f166c4ae4ea384f6102a74fc14507193a76350861e97631aac5d84e978b723072749c1450b69315e62b85b910ea2ca460e483b8a66116c3808e310c39026e41d89650b12163c2c9895112ba25343af8e9301362582749c65716093a1e1fb86e50e893a0e0958129017e043273fc5a512b930560ed88ac907716242c7859312a225744a6883b1273345c4b0483b9cfe1d7a04dc0a7015617ec2e28e8311162ca45ac85890b2e164c4a88939129a026c41d8b91128120ee4a4888b16b62d6405480a5068a158c2af80c701b61144231883b115a073c0ed893d0cbe085412348ad8c421c34182409b8b2e24e42c489510bca02a4053809b0112021c456808b182a1d346f2897512da1aac40a87430e561ca41f08391075e10b441e83610c6224f2741c56b014e0294043871d065616242cb8951127204ac09480db0219392625e8e49097d39fe73f89490156029c2fd896d0b8a1b74740c3eb0e8939fe3a68975094625b273ec6bd08d21a34290844e9cf30f3c5474e7587820e1a736c6990cf939a661a89da9bff007c076490187c60bc44808dff06f1399e13386929caf0c44186816b1cad39961868e61877a0efc03a4e5d86220c34317863302d613fc72bc29500e92ab63438293155a2d0a729c265070e0b043474e51871a16b43494d39853e34e2708c7290e5a) (q (ReplayFast.packedGroup 6 0x7940e6501994a240645314b8785d62e1a80ccbc114bd405e4e089b913862e244da5015934e27644f78ba3138135b66b68a60a027049c094816701dd4046306863ea01f28642a18a28a01b285c3068a14a01729945318a5f135e296436a90098c1a2ce279bcf371345401e2ca897aa00b2b8439c500393a2150c4e7500198fa29626a4cd49148d08ce1198fff812e02542024fd39fa6284a72dc3571cb53ff607389189ff7297467a8a569ff33fdc3a04dcd9b9a29727fbca4b0dce29227faca2d05cb163c5234233812e08cc6b983850e260b943148ff18cc63f3a172c3e1164e0b927ecc35d1eb93bfe7fa8a0a893b24d452a8a5b149a28a47f88efe85cb08cc24e87131ae60e0439c813d070a025c04a8021003a0f842d784c909ae11dc03a87150966199c2b182e503d203ac38f84031a423f643b38a5514b61b9c3a24fd9882a3f647f6ca2d0b8e291a7ecc41b094619267ec8a22883728fc2e38a24882b28a42e38a4285cb025c04a829705ca105420d8cb51d0603aa24ec23300421924330862908ea127403885dd0baa198433180531fd93fd6516858d148d3fce5058a2d0b2a264a7f8ca550902281a324c233004211ec1ec847909f612b432d8fe10c913fbe6238a4b0c1a29227f6c01d1be6025c04a840316a232d41b280ef024d3f9e5258a49186a26927f2c4a3137d3f3e10e81cc9f733f3c50c4233812a08cc3148fb91ae611c42398385070204f40e680750c963eb414b82df0cdd3ee67eb8fb89f9728b450e8fc58b16264a7dcc2331f8a12742588fb914d1192673386f70a4912767e28629004211d424e84f71cce16cc37b83850c9207327e2c629012e00842d785b10e2e13241c28475039a199410e42339ae63f8c2d6851104663ee62fc85fb083e3ee2119cd73070a0e047f18021099211dc09e80751fca135c39c84511f8a08cc3354fc58cbe3f2c7e28a6314ca297c52889c9135e1a647f34fc587c224d47f487431f8a3fae51585c714893f166768a6f1f8a179c53e4fe994b626ac5268a61138a3f9e3038bde9fcb025c04a87170cd6100c0f182df052d3f8e2d78fe18b8a3f7e1f087429f9707a47e54fdd8e721cc41dd87569fb7128c51f4fd98b8e28f27ebc5dd1fab17545344fd38b7228f27e8c30d06260d6c0764fcf94523f362c28a429f97192c0e64fc994c62f9c52f4fc7942e2f9c50c4fc5947a290456b8a449f872c644ce4fc1944628a45e08a269be737cc7e089810b2228427e0c5850b16261a6f9ca211be628327dfc593136919364f285a312f91276314802108ea13dc27d85b30a4a0e1424e864d039908ce0f18297046607327ddcfbb138d3ef653189f714be29441a28ad69f7727144e189bf14e22b5a7dcc5b107021ce438f87529f6f0f1403a4fb5811e0234048867b0e2e164c4524fb38122023c135888500e61b5c26e8cb29b8b04f40b5838c9a7f37143c783f71a7d3ec609e87150b62174c2ef8017181619ec00b859b113a158c07285a91acd3ebe12f8faf1c9a01d27d7c26504ce1c5c03884d11f5e1a3435e8a8f0b6a050c0a2801b12ba39f4457c8af10d93ebe12f85dd04453c5e7308f169f5b0af42014fab831a030c0864fa99db62c5438e4fa783e60d5418a4fa589f6180a7d1cd73188a16d27d0c46109723e7e27a844e9f3b01d46fb8f689f3707947814bfd868a2ff45444f9983de0c52691c34f1a453e5e1cf8c071f2b341c1bd4f93873e2e7a7c8c7d112813e3e16e82429f1b168c2cf897e9f1714fc3014f8995c21cea7c3c7af0ef53e161688c729f0705a40d84f818036005c00c88a485c7092c124828b05c53dfe03a8f7d88e6157a7bdc07102ce14fc2fd4f7985160b827bbc311061e24246c78df69eeb07d472b86349ee712442c14f7180a6049a78fc5d71e3d3dbe1b08f6d835e04927b5c2b105c11ba637586e89ed3038c1874f678a7617ea7b2c3330e3937de1e483c700e91eae27f8074844716c42d7813d09a201d2009c3a70026102c18087f7044608443d581e08c770fac31d874091cb0e9c3ff889f11ca10345438bb504f635ec0ac8df69ec7102c5af83009ec30f0c31b4f5f867e0ce44be4df58c0637d42fc4f5d83ca0c327adc04f096d06fe1f181be9eb3098c00c4ea58c1a3a927abcb310e713d560d885fa9ea70ee41db80749ea31ce47a7c3c51e9b0f0c03a4f4b8e6a1cc41e28b3086d70c341b583129e93267c1a789e690df1d045a2886e9d470a047514203866a0bcc1018e7a9e8f052403a818f07863d1612d83869cf30cac1888cec810f021c73c4aad810e2ab272bc0871cad39960438e649cbb021c72e48c1810e2302008c087002132fe0438cbe997b021c65e4b31810e2cc2636c08718d91cde0438736981b021c6064401810e10026a1c0871a85310e0438c42985f021c6174bbb810e2eea00cc0870031005e04380168037021c00d4b43810e2d0a57bc08715ed2b860438ae095ab021c56a404f810e013a028c08700a101d60438074955f021c5574a8f810e2a3a558c08715612b2e2a2854715953d0e18881e500813a763038e9c9e830a440fe4f3f85260c4a33dc087003619ea79ec08703e638d431984ff1cad3cee19c871c9e730fac4f94f37841628fa0dfc339037e1c72730c0871cc13cd60718f3386ae0c3a798c3e3037d3cbe0438a8f0d1d3cb626685ae9bbb) (ReplayFast.packedGroup 6 0x1cc2d785b522321714667801d03f2335473c8ccaa10f36b484351298bae175400c512781b62462892c3eb1395448e1cf837c95370fc454d51219eb21a3a88fc1950189444688c8562828304dc0a0911100e944761058fa8a23701d413480df011d44662d791070b69445e2da8ccf222b007479351138b62417437c80c1222335bc046510f97222462886d06706253be61748ef8a2170d5c09451099f46158c883c19120cd44164c1859312fd440e66d8b9119d9332e3a1871d21fa222c5ac8ccaa20329144c8859d143543fe4e685a513a943f61f889e099970fc466550fb896217e287cc9e114b234ac52f4ccb93ae332c4ed50f78b6617ec0c29084a1c7438c4eb50f59aca16ba879c9e107ca27da878c9df07e23fea877c1db139143b600b8146a1d7322c21950e99d6e439e2d7905d012a3112872ca170b362902871c3e313d943865038a290b2a263a86fd0df0dba1b5c52950df94aa1b9c52d50dd8baa149286dc2b905660a5a86cc5871455435e38e90d5866626fa869c25f0d2535f66be8a22a1a3041c2c150cf945a27244328992a19b40b412f868f0d26135c37d40358d361b5401a50cb939a16344e850c9a14a427c863c589212933de67b89c8a18b0cf454d50c38e962bda860c717203942fe2c389b4a17b0d5c1865017a02e27127d3cdf71f4d18066fb830c882f105c20c8600a167073404750a5939e01f44db503b8b4616244c1503585e23a527d8d03b14353c661cf839913653c3e062808c9ca337dc1874b518b063bc42db4b0fa07a1ca4119889f0ffa213c30e89d713da293473589a4846740f41194ab5934e40d4524441f943a28b42c48a6484672d645948729156900561198b51214a107c816801508d63c6423884731ca242d404888832132195429f86fb0d1e097c03a871f1f62178c58785629ca340b456182230122097c34786470df52fce27b8692802b2d4420f902d214a08cc00a8197216a2fcc237866108ca39448594bf3802a065c8528b51083e40b485a823321461a34291801b11062fcc84c401596a2107c8168629214a08cc7598ac30b5e3c3c44e8091008201142688d510cf6160c00a4fe19cc20c4a20fcfe1083d394685a809108063ec403a825f076e394220fcf19214a2d441198eb31586088c2d885af04be0e046b2873909621a3c02280410b06023c04890bb0cf624842fd85f9083e1d4a85dc65b0df5429678c8b51205a101284cc017214940ae851902b08e9417683d85b088271d3c2095047949e299482e8a56a05701cc7934fe385821a325a8c2331fc618a4823909920560f845a8846b08e23e8c85b81451106429432a90b8a14b024444385930b4a3e042e98c0a96a308cc7f18629208e426481583e1214a1954331866100a6428c7498403196a42e400d90b70b6a17542ee8b51191e1c840938df2a173221467a887ca14b08cc7f18629208e426481590b9216e42d485290b2a17342dc2e985dd0036005c20ec41d110d42de56190890b5d426604b82b90566311474985b5011e0e0409e8469213142d600b851b1d25429e85388a4a167221c44e80158b122292009c01500253e4e4ef8a5d14ca29847c989c6a163175480e467799ea2764175839f0cee301a857c72d0b72285c5cf8a18a0cb42bc83289b8a15f0ba403e89db200627644cb8e9513b941964e289b1138626dc4ca906513813e5e1758f96a08f40ac2028097208d42b6677909ea15728245158595132139a64ec8e69132d42a653485d50036005c7c085891139429e2c98882a14b3f5400d4ac7a0da2b1a754c4191d51428e27b844b08e942864ec86dd13b9427e4ef807d138d42765218a3f148241c44d1509b9bee0c4a84cc29700e9425e4f0807d139142564e8807d1371424e50e9091945a161c5054d4b8b8a41b46a589cea11f28344fc8595130142364e8859712f52e264f389e313de2e244f9502b812a3114815508b85d60e4c1bd4b09961222fa81fc9f119ea27ba7f1d03f04663e8c0a28fe32113311422580909deb3bd44d8508793b627444ea8ee513b9421683d85b29e273c4c4e050838dae313a840d07b1f4541fe52f86e714b141f61ad830ea07f40fc7d1818f20f7419c2b15079802e008a83bc599144141d64428be7004541ce44e88870b123e02838c20b154941be538832d13e941b62c4859f13f541ae2cd89d48827104c301506982ca3bc2833c0c1204d1fbe3f78710a0cb0bc4831c5431d2941860618107204e04aa55aca5114be2ad4531505f926a1caa82ec4a314c1416e50e859b148d416650e90578b1228b282aca050b3e285a829c4b109f611f2828c59b1479413e2c48a16a09301c403983da889312b42248478846708cc78c8019205a4122826c9ed074e26fa825ca710e3941261199047988a3f8a822c2d113d940f649a903d14a1410e15e904184c2073281fc3d91fc540f652f869914c540ee515858b132140e67af871ca06f3fe481b8a5f19ea296281bd037206a269a81bc4a319ea296a81aca5514a636644f750338dae231a818c7530bf13b664cf8ed913cd106e3a18741082a1b7420d502f93be273c2d1897aa05b0b0415c868ea057065c0c785b2a03f407c6d6902993ae276425189dca04f058c0a350259b5a408e4e689d10b1a2752810c9b9137a16344da501f9b5a278280eca75141228ac2c68a44a037))))) (q (q (q (ReplayFast.packedGroup 6 0x174c87d4a778cae199423890f108de18a487690651bee29dc85e810a94ef11c432b866514ee41942598c81035e442a876c65708e21d4c534914321f5387670e89e6a0f7277403e89c4a0d7276c03e89c28187030c0204f1b9e36271258acb151cd140c64f089d50b72273a6c2c9d907ca27ba134c14104d133660ca818d0b652ae68a6873e84d30254622843e84b336b4835423f97ce27720a0c1470c5209a411f86570cb2226c8af84730282226c29f8ab90c8e1a3c8908259222e16c212cd14500ea09648764141828e18a4134823f0cb2226c00a865722be11cc29f8ab919b21d4432380930282458266cc89b0a7e454255cc36b212e427c2ff90310d17171466445ff99e236b44ea89b1139633241d383eb1b0915fe2eb85b3030a17fa11fc269028e18a400a857f0cde332c23987f90d162ae489f8751047e41ec2d8856302ce01d466c82df06c210ba11fc8ab047e10ca89fcab920f643fe89685b09573457438c468b957243fc00b85630576037c88d80750d160ad414b50ffa2b6458a64ec06700e92ae68aa915d203915fe2bf87f989ae2ae22bfc015028e18a413486650ff243fc3a8846f227e32742f1857f22ce005c15d85ad018a096403a914f01ae059c1b788aa84b309648b4c2db052d459e8ad887d1092221c433916585e22a6e19e8a9aa27f0254049913f0df645864948433031616c287fd12d216632760a391610e311fe60a3847121fe29a464e814708de11c433290ff14d24574134862922c217143fc8dad2143428439f47f9861a0c4c1b880e301b201d43fc82591c654586237915d095a18a42d88583018601048adcf591c6543fe3a9915aa18f3d640e641c189ae07026c4cd8913e50f5e89f906684d3051c1eb82690cae196444d90c722be11cc6fb8dad21fe427a8afd0a3087e4422863c89b218e11cc6fb853f22c216c42e2915f0ac5458644d816507ba0a1c34786f522a243b2863c475221213ec8a84269828e18a48638ccb08e64584889901d1752158c8ae85dd01b609a28afc16b22be0f728b0d0b30937126c4688718a2af0ccc6e94ccba14611d4815868d0d260aec038801d1996025437d50c787ae051c25684710cca11bc8ab8df7213e429486388d18ba641a21ebc14720920f5c468865708ea191c34782871ae701d4578c0e90ac5234682481470c52458423a83d720921c648ae8af111a235cc1345163811e1fe28b0d0490ea6051c31484ad08e2456c534915d20d217742e282690afe005c15d85ad018a05ac1ed915f8e7e0a1c61850698b6241a42c1515d812a44fc2ef85b0a2b744b487d5159998616ba8abc4710cca11bc6fb90a51b5a41ac84f5155a166175c89f85b0a2a7212403e8880a167135c2ea85ae84d338cc7ac828704d138ce3478e3321661bea8a8c5d700493ec61bc817b026109ee383827b0e0132067d8903b19013c961be837b054a0952418c3a713951fe633d80191e4a39f44aa80230ff220c40df478582ca1e128a7c0dd21354516037813b04d3023c1345115944216e45065109a14640ac15d8018a10f1f8c3f650459f0e077a71dc3e313e51d7e82289a4828f1d7c0a38095087e31142688d650e722b8425887310eae175c71d85b0828f1d7c84381470e7241742e28563223205ac2688075050e2cec7974147a10e11ec1ec807100e616d488a8146a1d31cc48028756817f02fc02050878ebe43a484385d50ba631142da911922121c6423d847900e201cc259865f028e3bc400e87310e721d342fa83d5024624261b88908a10f43a484391438b8a44e686f873ea10f39e43af84790cbe1c5c39887390eae0f2c84351378bae439a77ac5b9147d332e0a38f590a4616ca3afc75f1996175c87a85b1096238ea665c75f1dea174c6658718a257284c8958a1ca2370aec26891210d1e096488d42bb8d1a0aec3494ccb99961d7c77a85d5226e44e4338846d222f445c792912787e22c9a88bc6f522421a3c12c911b0ac53bd62d7905d07b12bce54589d68ebf332c77a91390cd2450c88b875f012a024c2ef86fb15e62e94893856295e711b46b78075228a158a3afcccb1dea44e48a1875f19862bcc2f1475f99963bd489c86692286411c3a8875ea29b3c2436e8cc513b93c2666289d88ebf44e488b846d002a158c2ee88af1e121d7a457c017115d3c262e2825916761a3a457ce7d12ba0064457475f80ea0394074816b01be059c063875f1df23c223afc0190ebd3c260479121056a335c21981cf1ebe40e44458b5b060a272478489bea22f11ec1ec807100e6445a8a5c213039945264e2914786660c0a8a2c0e51231450e6658ef5227219a475b846d222545060f181cca27f024c37d8140a22716bc26b856320ba444c89ec0930df544ee3558c06a273197c44d8d6508ee43d434685b500e21bd40c890ec9deb332c338866b226e1c5c236845122723bd42b180e101d2191c5d28d6f00e93bd684b8dad213e275c4cb8ef513623bcc311834912d944e666586710cd644dc23685630c8e444a89bc89b08f60f640398693087e3d6479350e78b6617ec0c281469997332c73c90e6a26b07bc1865133894627ca898c2dd085d44be8378fbaa1cf11e41ec865f0b5e439c896c5d30e3144ae50c84a31429439e2e28fc71f9243c42cd8fdb947a3f6c5214ccb999639e688490e69997114423d83d900e2) (q (ReplayFast.packedGroup 6 0x36641da838721ca023c13550e5876a0e1c74981c91d75366632f845105ce1d4c87d85d521ca219c442886d0046366444b50e58032086413090738c8e0b0a800c035002a05048b091171d26226c73388b920e5107623a8035170200540a08e9308a2454c20e8e6714d216bc21f85c50bba0064130838707223fdc872900114f7314453d8bc2a1cb439452e4ff79fee1cfa8b2c0891555458e4f28bbd142d45860a185d70b6545768208213115d446e50a90998b122892795ca130aff16245114475806a00540a08e930c3218a423a86551aa201c458a8391196a3a4c5c091150b6a0e0c2bf8201039a34b644b83eb217115fe86f857f0e823ce479583eb173e34b444f8beb154915fe46389f088eb18a401a801502823a4c5c0911b0cae11d403884fb1d76328c31487530cae00d474985f90afe175432590411106023c84c5041a08200628a9c035002a050488b8718a26f2b3461a4ffb93ea0fac7fd4ebb876a36e475d511b806a00540a08e9322424456733809122271a3415d86faa2132874844c59f141534ee5cf889f17d61da45528a571e7627ba0a0c4f707b23984314838707123f840a286f904be096c8444035828233dc01a4b0f8b0a289201ac03502822c3c69d865b2211330604b8cc09a772c3c01a8d3b22113dde0478091011a22ba69dc1410cce34ec01a8f77203d442e52c90f994c627dc873c6dd118d03ae39080eb05220c3a81bc4a313ad3dde5878563210a2c3c23681410ac603a403a80e11a76444c38a8ba5198635ba69dc141161e00d42b18d3b0cb63dda818c07d137d34ee5878563006a34ec7bbcd65223134ee0a080350cce2514587846d0282158c00a80e900ea34ec1ac8df70e9e10bc145830c9a770504587856301d22e442588cd98e3e37d2587cb0f028200d423c865b0cce251666c88f312892c3e0a0803508f2196c333847b1a7611441ec8b0f06b23ddc88c830ea04b0fc47fc4f778722302481e90f921be1cac44f8beb151639a2587c0732092442c0fc81c90d263fbc87c9037161e0fc48184d3b828200d423c865b0cce11ec03883d920a6005469d866706b21d3c87d91190b6a3ddc00e8cce9a770f6423d807300e24124173910b03f207240e3801d0d2644dc87386f70baa0b0c4574035806a050467bc71f0e6133664f08ccb94b234cc53148f380fa34ec4e243d78dba190a075c721062100d6665847302821984331865519b200d473c85630e2a40943fc83d70b62171429f874f22aa180c0d681af01d6005c59d911a806b336466584730282198433186550c5233dc87c803500fa3c644e289c1132a23cc4d95085a2323e8c6229065812a419a01ac99713b227744d889cb006a276a67bc7150ff2158c29f871f20ca33dc03e9022a0cb1fe48aa860302ce06c406d915b22a533666658473028218a466c83590c01336666581410caa33646049064a10314fc04a85152109419621f908098130aec3fc8c0899b3050431486550cc2332c239906519b23112832c4d70a7e1c5438f87210ac62e4418680e907ae0f6c6fa85b1050e330c3474ccb8282198432a86291aa2332c33090a30cc61954314911520ca1984851862906b2446418851158cc61954824910b20cb1c54832510ba2320c4a4a2c945136144266b291109c8339044f6507794861634514502b8b1a289280ac9d5139e16144e84ef590ea1c0a64bcc9713f641dc5064c4d989a28526a5d1151459313677a8a58962b0c4c186835f01d9096612c90a490631b746114557a2ba273a24dc20b18990f3678c88311361051e2ab899e8283051c0a087310e720f3424d8659162a1d5c80283cb09ee41ec83586d719652c560a3849b0cb20f340a087310e7240541c8874d162a11cc65e8cf113be297469e8a60962b428c58a91171a9616ba7b8cc2313e9336604a90808937051c0a087310e72126c66c847315c21d5a66cd015214611d40388757084610a42da91191de204945d4449b879a0504398874d22150f360a381410e72126c32c83cd13be26b45308cd911820f2c6d64cd993be1ce41c889f505a245821e6c49b1136051c32c81410e621ce480a902b0eae40141e583cd079e108c27b84731e4e44246d6801d19b203bc7b8902ea0571ce41c887310e9a40ac2398cbd19e14586480824f0d1e1b4c5454cf199e241ec38e88930eda458c8b08996a2c701f44d9899507ca348a815c89b214611d4815910900e213ec00e9136a2c3272c1f58d228937051c0a087310e72405466584730935457e4e6859313a1126e398873915c21d5c3fc849aa2a333cc6c4873ea02b12b423886570cca11bc65e8ae10eae234484f8cf1214a1c74449876d20f6454436e8d85202945468a8915d8b1227428a8c07d184626ca8a7c0f91a1d45164ed9165135144fe2e285fca20b4414585859713f5429e0ac84108bff28542cd8a3e84d3005c853414184d205042ff8146a243437c65951178ba616ba886c69b0e05442e86f90d9951642b689287408bff42042ff4b9d9bee2e722ffc5ff20d3171411fccc5047e276a2ffc5ff214616ba58ac9df14ba29844fa86d7184529de86c8a1a8bff195c33290df14ee17fc8768b2d20d242b46d68b14a1db12c425685d30bf6160c0d690bd9de216c22ffca770cae1994878900b0ea642f42ff8a770cae450c834c4ad0c5216c4834910ca17b) (ReplayFast.packedGroup 6 0x43064fa83a7138d42ee4ed89d9177a272a858c99f144a289c10590109ee33dc44ef50a99cc23f42831ca111346418c52050759cc22c52839c20b133941b6219842f035e0dba828c58914293fe64fb8a59177a297a7f8c0450082160a7ebc661192d3f565038fd38b3e2862017ca030b3e285200ac02f089600542d74fcf8baa175c00d4b89971227c27e3c667192d3ef650c8a290b16263a0ffc3b506b23d3200ac02f089600d40ff80149f6b3ed466389c29f6b331c6ac89a89e9b0e1c157842e999f1e146674c418e2a325a2d0cb7f13f616844c14b7f8b0e162c4bf49ff9ea60e1a00ac02f089600542d7447d96b60c0223cc9ff16fd0056017844b002a00d483441fb8e72119c7a64015805e112c01a85b5027a10fc2e28fb508f23f1c00a84611abe41b488b89fe802b3f3c7eb801b002a01d423e82570cbe07ec730838683f700840fd8fbc88f3119c2e284791ea6050223cc13d08ce01d4231801508f231027e7c62908d611a403a8fbd8b8a3ef46afcd5f14b93ef62e281411f7a3eee1db8fba9f7b006c2ee8fbc82831d0c0a08be71e713ef601090a89f77095c8b44fb5805e112c01a91429e8b0fac4fa4f0f972627b24ffc59b0b3e27fa67bc339067a2662620c01b114b095c1c3489b8e861cfc5d286e702832e4c4f84035887e1fe415d801a805f00bc01a8141113622942d785b1216e34ec62283830e260a4404b8ff121ea199c7e748a5805e05040ff489b828200bc01a801503fe42dc7a28d3a8c8f12043698b5683ff17143899138828300bc01a81ff02822b0c2d785b10446050c1c1829109ae00d43238ead22b5191e26b808f0c8e1a3a0a0c02f19ee07fc01a8671114a005401a814109ee16b444d83d8914b005401a802f0282198433890a309ee16b444dcf53188239120ffc035002a1ce40ff86370445191e37d90bb0caa35920ffc015006a31d401781ff11363a4c3898f7683ff005401a802f0caa226c604402f805e07fc01a80150c8e3c3c323802f006a00544524f0f8ce213dc719c6710b5a10742e2838f04be099403a816b1c66447c85a4e3390fa2e5401148a58b8a226c4524d99a226226e2d683888ce316d41c186928c8f00bc0ff8035002a16bc2d8822309ae097c1c3825f02862b0c1488e32805f005401a814103fe19c4323914308a234ec12d838707220f0c1db90471f7644bc81e802f1f7919c601a864703fe050400a86711fba1ce41e1912d1a7519c6314889b0cca19c469d8d47087e366423c90409b33084c38c85dd127134ee2d785b109ee322609e80748ce3096c77a838704020e441db867114e21c744488acd21be1d045d2901116770fac4f8489b8c5219bc23791430b5e16c4622813d012e01d410e8ef48ce329745308d3b14c9191e0ff8035216e17146a38e9310fa31f444241ff806a00540ff889b1172191c133801902860e3a323c1ff006a005433886470e723d8434683c509ee01d2338c1ff0ce22cec32f8d650c8e1a3259dc1ff0ce200d40a0801508a22cec2e28647114a1a3c27b83d90b5a097c03a856302d60e2259dcac3110e2204011886710da22541a48c890e3919c60ff8035002a19c43238bba8ce307fc01a88b91136005433885c5114a13dc2d68389071e0a1c03a83b902d62cec0ca8f0e967717145c98954914b2cec3464671806a195c56188a488f3177485841ff9b3200d400a81ff1f46050c0a284790ce2197c87a90c1042a175400c8ead04c208e483946719f4604f4338846d00ea096c1c382910c963bd223cd0b70b8a41d20ffcd99006a050423d847907b201cc32f8e93087e16bc0ff85c520ea3f5c756d041043200626ccc0350c523ab47d184730286051409e80750c963bd46cc4fb387861ce277ac25b0399366604890b70b8a3662756c657006a18a48518e93087e16bc38b85c51faa3666325904120e92b9634d8ae5173d356e87789ae99131aac6ad888a974b0fac4f7487f8fae19fa32dc3a7173d1076133838e846739846448fe0828308cc38981410ac6038443f80350466196c5c08015083a43d438a8ba5046600d40a08b810cb600542b1841d21ea17146b28e67227133664f683eb1ff1107607080e90cb6107243fc2330e260504119856301c203a400a8b91006a196c5c0841d1aca11dc87a843f09f617547bb801904c20e1c1da8cd88cb718a423987211cc911d61da8e5a846700d40a080151722158c07480e1046611d42368ba888eb398403a838704b6221c756888e8467005401a8141170211d42b1823301c2196c6b2867121ea10fc2ea887f114b3ed4441487f83ca0854820465b88ea158c07080e9172211b47308075070e096c38b888710fe165c45244758ac608cc07080e90cd210762368e6100ea0e1c12d8f768467038407484731cc201d41c3825f04b63ecc0114141806a00540a08e931702114423a847b08f2414c224807100e61074333865b1b323ddc7338ef507220ed47f7903d0466187455f8b59114221d482f89af14b2298c52f89f70daa2fa277ac38703922c52119cfef207a29245288a4d134a27b45258fd30daa0b441198ef49b333a4c5c091611eee399c7f786f721ba22bc130838707220ed417390df156a0b0c100863f2216215c594905e883b10746cc8ca2a00341445094d9988ea11e420e847b00e601c401a8b81002a050474991612002))) (q (ReplayFast.packedGroup 6 0x1cc4827874d1a56157c3328478a09f2a2c85d4f858bae16c20e0c23b03822cc409e86bb1f093e764d48bed14a53e1686f8bb7976e1cfa719c5c10b7e1dda665c5d30b0522061cc8f84847708ec52b8a610dba220457fca8b13bd19de7158a288c4f38cc5344521a09e289a11dc23b110234ac57f84a10cca442433b85210e3a336c695871d065633dc66586270d7a395a665c635199607d40f684d71e4d332e31a911303ea13447ce4521a212332c545914d0a1e1cf43698889152e222c3f58b2905e237b4290869718da1ca40a6914523061b7437289a7142a0cf42df87f50a99460e4d590c514a914861788889152e222c3f587690a4218d4347868d0fda07d40f6824f11d213441c8837f011e01d409680dd018a0c3c079832b1a1d3dd6307863c8cef27644ee89971eea1b7459c871d0e1a22444448acd152e19da884d0df22fe30327fec59b10893e9e75c850d10ee2fac5824c0d93b2265c80489da95ff08ec4408d2b0cde07cc57f863518da45148c0910903e6318431a8fa70e3a0cac6064fa78d7a1a5c4458b291d7a2a2c8a68d890b8a3ff47d35181939a167c4e74affa2fe27342cf85ab139e29e44bd423b910208ec33284a115fd45f668b858921492bfe83d8ef919da33bc4488889159a2a5c47986779206250c4ec89970dba2ce41058ec30fea1cfc30783250c8615dc2868afe847719dc4408d2b04763be48be83f10e8236a46a2888b16521da41cf8c0722ef1a5c3f6423b91023be44e6859313a222044d883330e3a222c5ad89d913ba1b7439f85c50cee34ac11d89cf22ee18d463086bd0b621be42b35177839e1594182423b8ad622044ec89dd0dba26c4199871d11122a5c3fa89e11d862244612888b16521cfc4a189030cee08ec34b8eb91dbe1d8a11dc3330e3a222c5ad866f110234ac290823b0c6a073c0f3823d060a2fbc42480c712f6040c0934677910219dc332917722ff437c545517d8e3a45ec2cf855f22f145ee19989b4a2f30ccc4db5177a1be240c4a189e1139a27744ed89b10b261a6c1998e3f0e7e1d04299852b07f20fdc3b146778cee425a8bac5a312f145ce17890c4a28b03a42b34c318abe286a3f6c7ed06f21d041278c30a25b0e7c1758378a24326d485cc593137136d61048db49ffb1be42d84fe189c201d27bac33d132d34ae31280148cef33bc44588910ed22ca45668e690cee270c4e08c35132919de695867714a534ae69591448cef0fc433b48818382220463686bf0d7a04f47ba8f530b6a1a241c64f759d7617141114ebb8e861cfc79c86dd174938ce7fe8566910322040e086270c4a3dd43328e331fc21b3c03884f91d26157c75d4fe1876a0a247898e9f07c20ff41fd821d1dea42e4542801a9c673f841de82891c653dd644081c10c4e18943378b1f1eea3f8636784f91b1e16ba7bac07300de3dd41de82891fc20d6c74f855f01d9430686f8740a02f13e48904f13876e2a52440d143038222043678f0d89f216ba440c1c1051222041db8e33a1be23826cccb89150e405a440c1c10d2e22046c7c5c5028122064408d8f14c2299452e90c1173d363e2d784c114e21c7444587690fae437c7898b3b1e1a2e92440c89f0ed2437c3a0904b1e8921e609e85b085cf006413541c1802a070417386350a4221e443d83c500ea1344749911490f30a4443d42e78382005431a888105ce19940f381f114121cc47ee8739078a01d443c8887158629de2af85d314ed22060e080150c6a2e040e782e703ce07c43988fdd0e720e441e2807510f222048968ac290f342bc26685f11b1d0b9e0e080150c6a2e0486f86f70cde23d46cc81eb038e1cc47ee87390e9a0f1417380750a7a140426488791c6545b61058c3505d22b3c73d50b5964e16c2719c38f0586050c00c4d998c6a2e040fb82910e712b96730838883832b948b681c1222613646cc902d032e257485a801900461b745964d998382444c26c84d11c6636628b6c01515ca18d4561916d03d6088a8b6c0150a42024404786fb0d1e097c111452189b2113c34685212225447e7338267039a135c34782bf0df52b968a18ae5002a18d40f9866f03da07d456185b10b5e04f403a84cd09ea011401f84b6a13b29042c78a269e5b12342274ae5a1be450c43c8ae5002a3cb484e863503ce2b0c44390af8b6216bc09e84cd00e93cb6572909d22e2073c0f390af071e0e1c0a2813d072201d47968881919a2202857cac30b6204f403a826b1e5a023a5fdca5f17f6298a84ecae5002a07c431a4ae5a286402c00a8ae5028618d447a838ea017437c43c4ae5a2e200548b981f7036a23d486f8373070e0e3c1c88165225e01d42af900b12de295c4d68a6114ca29745cf869b0c1a227c6398ae517d60b341648253223e44e43a087c312e1402e1c881f7038e23d433786f722da00641618427084a402c677888b11222ca456690af0bfa42728b6c01522d945ce47a90df05222382542ca85012145c600a8634a2df0edc6168ef4a2db14dc2648500a2d70d5c7ce51698da62cb233dc0170cf509a600c801b04d1459e0fa8fe085af1e0c3e582d6a2b700542af515389a6006a81fc389071a0ae41354f13a07e1d04789915319ea258c49188df11ca29628a9c967124e238c4728a5ea25f0a441ef511f94ae2c1452e50f58036050c2db50ef8b12284a872c1ef1fa1) (q (ReplayFast.packedGroup 6 0x460c1f0818307ee0ed4216876305be0b7428190af115d0e8e25191fb0b46263c38e832b009a06bc09586770666271407185c517420414079892b11ce25ac30286d321be1bb43778ffd02fa211405f9027036a07943f090fb16521fac15589dd1c1e319417883a3178a2012422d1c309b22d447d78694864f47ec251892b11ce25ac30285e502ee070482386690cd6222c448888918a22d645668a9714b62fc404491910dda1cf419389c5108a464e0c0915d86662efa193c4a30da61bb439e9205125625ac2f2856b23861d8c0b78181064e409c863c33f131d409e1aa81af009a2e840958103017e079487d89dd204e3c2c5998201218d43ee57584d722b90c9e0c083271d8f168c4c7432786aa06bc0268ba1025602fc687832703ca2774100867584ce07320bbc1c1208e05dc87d8675149a29244f686dd0e7e1b7451e8a51123e257c46d8f3b111622445948c251d8e1d041f68e17234519d633a8a5514b227bc51f91931e761aac4458b29234e1ca439f8e8d0e8616ec2de86e507de15328c9ca3f14b2237c49189631e761aac4458891165230948d387290bd216ec38086e5234519d687c84a312d6239c49589f31486464c4e283450e3a222c448876923722ca41558acd11ca2dec8d38c6b011219d28c9cf3b094618144458b590b522fc453c898ea1f705dc0e09001208d42a685485fea00317fc80090a9a3f6416c2518f918b36290a0bbc7530382411c334866b02ee43ec2e2919321523e448fbcb9514993e462a785e5044218147c889f71392463c6074f91894625ac473892b13e627141a2871d0e7e222c44987690dda1bbc59482ab0eda23948d38f90a3272e442b1855f01d212c46fa50fba1f6157a0bbc1c1208e05dc2e9911b1e56382e90291fa82ef07048238e0b02ee42a652a8a4914b227045fe89ee82ef382c0e0904702ee30ae46d895f123e29444f689bf1eca0d143b483eb11c905de8fd9205038219a42f28753208e19ac11085f9095e332c53880f30e3a222454b8ebb02ee27dc61589c89c171d4c0e090470cd219ac8c9911b1c162b0c8ff85b123fa04f485451938ea607048238669232647dc8778e0b1445481e53189f7106227828fbd1fb0382411c8fb92058b1247e2901c16702d20c3a8fbd1930ea607043348e0b8bfa17e42578ccb1c1616c20bbc60511222b348cc888b16b22ddc251896b02ee27ca5a8c4ad07b22d428c9c7530382411c334866b23ee284c8ff91fd1cca0d6c8c951f78382411c33586690ea647da900c13d01d947de8fd91f70e3a0cac8fe8e6523ff07bc0f290af15863dda8fec53d0bf147ee50c84a3143947de2c491f723f328a42518a2ca3ef18144458b5917e22ca48fb903d1dde15643948ff8a3ef470c56185fd0b62088c8598f77030a0ef40f788af208631d28fac0b501a947ce12f838ca3e30ba430281db065e30d469a8856a3df0ae41c44f5b835e3d6a8f6c85f1095302e00d8c0aa3d73d4c1fd84329a6b2d645ad8d35100947a600e80eca3cf0d540f78242a3cb372c2d7494193a20bac4dc415982b225028f1ccc513a13e461d38bb507de20f404281591f2147862dd86b50e51477e0d29066a3bb0ef489a4e0f8d6e383a8edc9e323b3167c4f251d783061d8a8eac8150eed474e0f1825d052d47461b081af086d473e2688e66a39b31ac8b24f179e2e01d28e5c857186947260a28ac316660e3c2ef8265002d471e44f88e5231b0fb48c644858dda121431e51c58fc2126a8e1c4d91e5947060b38562a37f16a44c551bd9ea646a28dad1b513d546ee37c8562a373222c4488b2905562b348d38089234546de2d4897aa36b16a44be51b3813e02842074ddd802e37727dbc5050c793d868d48f611f6d46c665e8738a35f3d4c1328386a35b166c4f551ab9cc246a61c48387027a466a8c8d1910e8105de38e8891159a0224449876d11160aac5948ecb234e46446568aa9168a1f4453f82d502ee103a8d3c6b7234b0ea439551a38b92172c53f8aa90b7a0eac396420984121bbc76d51a189e618728cfc0a1013a082c1164ba7974e01d28cec3872337097c03a4ecf91261db44458b2907563b3c39642ab96522d6435a82ab1ddd466601e803b0c8146463028891159a022439e81831db618f401d9190a32f1bbc760519589a214028c9c5a31311464628688449d930ebc764518f91162d642af8bf188a22fc400a4b61850a2d828c6cecb0ce9462e23f80f30b05462622e86b50c3942ee2858eaa98a3222c4488b5916522b3474e8c5118762f0c582808919ea09f4277815f1ba91a865ac8b290d41110e28685730886121a7c6c4ff002933c60c28a7782c206c245bc48d008908ee7c688b71301070611d8d2b038242ec35d863519e2295c53086dd231219940f381f114123c9c268887b0e62401403a875702ca29dc2d8518993be3dc4460918b1b5933c6695823b21761aec31a81c119e2079c0f88f2709a221ec39890050eae134403a816521fd33c6695823b21761aec31a81c119e246248c5c3cb10f5462635d88f50d2613448024cf18d761ce41c88cf105221aec0f68cbd09a23c9a878c9cf1846279285dc1c1217643c28c3d1171489461667b871ca21307d431a50bba1be070411d8d2b2212199485d8b31209e2bdc3a6823f0b8a11e42b381630b61460e54589dca17708ec0e0910921be) (ReplayFast.packedGroup 6 0x316c7f78bf1157e224481c47ab82ee0bec0e086690cd61eac640404380e246c40378f611e2e088c15c82670baa175c02147ab86b601346cd8c5b1fde1eac65e8f8d197a14f41e08d9b009a12dc70585010d2e34c488c8c129c171324266849e8f571ce434b830d03de1eac698c1cf03de187c03a884b0a7a2be425b86771a62446a62dca8f002a316c39c4d9b86b6038c0d5885a98b736bc65e872f18a314f48ca44ad8e7241f40718a8e85f705dc0e086690cd60bec0bb875709592cb62d4898c895b36bc86f8b2d08010bee2e985b105f62e442af84ad173b041c66542fb8ba616c488b83d905f6174c2d891172386134465e91b10d862a3c37c813b062607947f848459d8e2862193c1ef00e90bee86f8741209e0f8473a8b81027a2b52107ca5513e62ef452d417785f607041078a3d02ee411c3358327137e435c5288a4d14921b7448f895f11b6101c110888b11222ca461288b118d61cfc74685cb1d8602146708d9a864f0bec0e0820f147a411c2cd89311722284a107c2fb0382411c10783270746128c17291f8874728fc2c78a24864f290c2c78a28841f0bec0e090470cd20c9c1d18845038219ac334904702ee0bec3a883270746083c5ce8b9514b12e761b084a30d5627047b2888b18a22ca42ee85df0e561d0c4ae839107c244c2107c4a1173a24cc4b98a59148e272430286dd0b92172c19982e91f521c74107888b11221e1c566881716e2110c4024b9d894628fc4e085c90b960ccc38e8a7d111616ec2de8b29102a3b0c2a643a39486271452a8a63173a3d9452a860514c624ac473896b11162d6459482ab17e22054635873f22721d0c5bd8d0b0da6470c1f083a313b92e7649588e712d617242e583330e3a222c4488b2905562b3440a91cc864f0c9c2b68845908a2d468df8a3e908b128c6a4456d948615862d4898e864f2e4485442fb83820bec5268a490dba1cfc17d81c10cd619a48238177064e288c5288a49149a1b7448f895f11b617142b689bf108a26241a5871d111622445948c2521de16c46fe8561002a1a5c3948b510e5521160d785c5144616242588a128adb0bec0e0866b0cd2411c0bb8327144615b42cb89888adb2e4487743279492293436e873f0ba615ac5288a49149a1b7448f895f11b617941108327137e15b44c4834b0e3a222c4488b2916b6309456688b10e82060c1748ec3019e1d8c4228eb914261a5c2d8801518b5211636e874103060d2c1748c931d862fbc3b181e11d721ec43588cac8adb26fc2b5891f12be17941b081af009a04ac09490d5018e0414174871d1ba622241c88a970e823b0c3fa83e10ec610b428182dd190d0c9e2e98b9d1492293436e874107c20c9c57983550ba60ed48ff83891586480418a43278e82060c1f083550ad6247c4af85e5035e01340948af3020a3b0c1da83890ec60c9c2818c8685f705dc0e090470cd219ac17d8a5514b21aac2b688451c1627047b289c114b22954355888b16521cac603873f0ece1d0c1c889d90da60f845dd8f1106c206bc026812b025210b405f82dd1f9e3aca705c1c10cd605dc17d8669208e296452a86ab0ada21145128e0b1e23262c2cb8a249c172e4482848458ba621144e08f6518a3296452a888b1652301c39f87670e8627643698eb307c20e8a422c5d306aa2e7450a85a31316211439f456d8b8a15b4512911b0b2e31444c5456d8ada1c741958e0b06662702705c56b0b8a29545ce8a150b46262c0d7804d025204144228e0a9dc336843804e0b9246258c2f28ec30e822a2c1f0818313b21d8c1da8503151a0c9c4ae4845809a06bc09481050da6211486f4b9d96a62e72422cb91035e0134095812901c6211405f81e521f642f22b6c56b14b2295435588df1246258c2f2888b112222245948c25152e1ca43958eb916a21b9439e856d0ec6464c4e04b5182be1c0c380874104f234e42758ee08adb0d5452c8a550d56222c594872b072222446128eb90ad6171449189630bca437c37290b30ec6445c2d8816f09a225745ce8a15064e168c4c5432785ba06bc026812b085a0fec83342fb85f6298c36e873f05f605dc0e090470cd219ac2e2832716a21c742b689c90696264c628c1af096317ec258855e8adb2d4c5c88b9d1326165c8fc43278b8a0bec53186dd02ee0704823866b0ada1c741998327139118f61098f8e8adb47ec17d8a6302ee0704823866b112222245668a9716e22dac23f850d0ada27249028973126617942b58ccb01e6457410791d68adb171453186dd064f0d5454589e123fe1e3217dc1770382411c334866b09460c9c17d8b510e3a1cfc1958e0b0ba6175c8fc8597131e06bc78842fb894618142e28b510e3a382c5a98c5123f215bc2b685970c7a263c42b8b91165220144e282eb05f61d044ee905f07c246f2705c32b21be16c42d784d118a247e42cb898f035e01347d5812898a32e745e2c33313892e765ce855f23fe43b25a8c605231d0c9e25181770382411c334866b23f60c9c5a8871d0cee168c195898f035e013409581290666271439f80e30ba6041436990df108a02fc0f290fb22992d46302888b16b22fc439f91390e860f8470586d3238645341d1cbbb23923dda193d1fb094605dc0e090470cd219ac193871d0b1219dc2d1832b131e06bc0268ba1020a0ccc4e283a30b8a24ac4b585e50e82)))) (q (q (ReplayFast.packedGroup 6 0x18144458891111213a45ac8c25159a2a5c02e805500b6017c57a8eef0e061c048cc8b7116d6075414e85050a6a10ec413882d10261d643c187d3090e0bbc169833907d2307a296c20f108a1d342b1855f11864212278cb9d0967158c2af8dfd1f45117e0e08669094205dc02183a307ce1a5c547814d09662bfc7b286dd111622442748b59184a2b345bb8af51dde358c38084f116e2077429680630876204440c845f0b0a121a57fcaff074615b257fc1c10cd205dc02183a307ce1a5c547814d096612842f28b0109d21c74607834b118225f2274c6dd111622445ac8c25159a2ddc57a8eef1ac61c045b881dd09d22bfa580c605131e0d2c38e888b16b22fc42af8d82896727144bc88d10b4626dc2af88c1096626cc69883510e392bfe2828e26895f2bfc4c543e78746010c0bb8015095e437c5808a551382262c529834b07ce1c72580cb010abe2cca580c55f16022f3e3a68730973b45d44db4b33973a2ccc4c04b9d8b46166c4c34b019602168c8b14b338b52168c5084b0192fa2ef44c64aff8b462852257c3a3002a12bc568c55f190112be0bb84af200a29de2688c08895f07043348177074612bc3ab8730895f00548e18c510ba645542d88a770bf612bc5ce48d19bd626f22f7c25f1d3d0e8e0bb81c10cd219ac02685ef107e0e8c52b8a610dba234452e91390b8a16bc2608ed316c6218c4278beb16010e8e0e0866b0cd205dc2f7804315a227041d18a5321be29547b283e791161f5c5b18be709822f3a1d1c83f074620fc1b0804d15fe1b0454781a9025604a4072816307cd2bfe1b0804d0e720eec57083cf09a216d488c8ef1024d2b460e0866b0cd205dc02185ef15a2234462d8605107e0d840268aff0b362ccc2af846d17e21b3442582df05262be46bc824298b70704335866902ee010c2f78ad111a2005441f804d15fe157c2cd8b338dba08d454589ce95ff29044de86991a623d92468c1c10cd205dc2f78aff038219ac33481770bde20fc1b0804d11a21b0454781a9025604a4072816314d20f9e59985410b6a16c41ec83e695a30704335866902ee17bc5688a5b107e3e4450c85630abe0394236908519ea005403a83e11e252b465688aff95c2021c26880150a0214dc8894ad1907e290c1b0804d0e722a3c0d4812b01ca1fb241fc361009a1d340d785fd1c52175c74145ef8bde20fc7fd45ef907e437c021820f15a20e4457f8c5b13de28fc4e08a53068a1a6438e8e3f0e7e224c2f7876d174a103262dcaff15a207043358669008620fc107804d1a9a1a5c14a8c6300ea13fc62d855f1f5d353657f8d4c98b7157c7c74aff838219a42508043107e3fbc10790df0bca316c4f789c114a60d1434c8afe98b707043348ad10cd6010c41f820f21be01340bb8f610d3227c44e18c0f111622445ac8acd1602308c29e8f4f13b52b460bb8ad118b53ebe7d78ffda35a27927d7cd31181d3e3e6d289b695a3070433484a1008620fc7f7820f21be1794468869715a227bc4e08a53068a2bfe56b871d1c7e1cfc44584e90a0e1f5c29a867d104e20747554ad18d2e20fc7b0820e907f05dc0e08669107e295c53089f515a22bfc3ab8d6915621cc26b4c6dd05f52bfe36e8d6915622bfa6b4c6dd002a31447a782fa95a320fc4fa817718b6298452b86dd02ee234454786c305f604f411185d50bae19ec132838c91a31ce40bb483f808605dc41f83911ad22b444688d4d8eae1cc40bb48d19ad220fc1c8804302ee2344568c697151e2ac40338f6115a123460e086691ad220fc1c8804302ee00546288f4f0abe2344568c963124627bc4e08a151b0a27641a282eb0e3a374c44580d316b61fac6a68c2291a3412c36e8605111622444448b59184a2b3454b8b771ac62dac5b8847f11a22a2c4e589b113a2121424183eb15a245726b4c83f008605dc0e0866914aa27cc4e28605068a1c74445876916b22fc46b487570e622a3c0b5856710b135a66b4872f151e2ac40d589dd0bfa3e362e291509ad327cc6288f4f047a277241fc177107e316e3ab8734907f010c0bb81c10cd219ac41f8c1303561ce434b8c5b1ec227bc4e08d8513b20d141c982eb0e3a374c44580c70fd635a40b64f61838219a4335804d008634c48254f118b1226e2698c6dd111622445ac8c25159a1c042938b0098b706ac037804d027a088c0b685d30bae039439a85f11d060cac38e888b11222d64566911b1603181436e8bf1160120fe4f989c5068a1c7444587eb1826316c4ee83e507260bac8a8883f06f5316e0d5806f027a088c0b685d301ca19da609ca8f0e71216652187ed8b3628623d5c9d50b36273a11ec3e507260bac3f6404382ee0704335804307960d5439c87ab10b1010e11e80431ff524962ce8a44808708f44fa8a5714c21b740bb81c10cd236bc3ab8c5b00860bea42ccc63061a07bc80b807485f7308c4ef423d82ee0704334866b05f60f2c744885918261ce4631892506aa0c3411e8d3098270f2c74483550e72318c763830d03de304c03a4ec798c601341aa830d1a6307bc03a84fd09fe13e425b857b0b5d21660bb82fb038219ac3d5c3550f560f2c18647ab86aa07943de83cb0e721b0454786c30f56037488c84d90cb91eae09e88591e2d0bee0bb82fb0f561d5c3988735197a304e27f86268f5705dc0e086690f562e442b1855f01d2) (q (ReplayFast.packedGroup 6 0x157c2588d65002a13fc84090f6910300c47c88f8900610e861688f6281d7161451f4031834e285401889c1034e2764021807d0cce389c5014031834e2954021803114a62b4c77b8043034e276452a8a590062294c86f869b142a258c49188df14923fbc075866706ba280c350845b10ea29ec5d8869d0e02057c1d0852b1a161d02075c043034e276452a8a590062294c86f8ad30d3619b44d3888101d627ba569ca3f1dca2b4a018c1a7142a010c0188e271a2500c60d3804315a6069c50a804313b236c46bc8a5914aa2924355866d134e3b8401889ee9b63069c4ec83f11ad6106a6bcc667196d356e50a8711961e28fa0d3c0430e2a1c44695855f034d33ee47989b0834f069c02187110cc2198c8529095217e35e4331807c8e23069c0218cfb0cce1c44258901e99f71c442af905d1aca10fa388c0432036199c6f5448593c223bc499897314c6294450e89af145a356c7e682eb0c0a150c67d87110f1e215c3ee884b041212146d88e251a161ddc3a385cf0f0537ae021871521263d842518dea9b07360c500501b834e405e83d90971c52128c8184ffb857a087a7e6c6dd14c53ebe36e8a4c9f2b025489e4f8f8cce31020d3cf8f1a56157c0d34f8f9f1e069c7c8c0430cce47927c7c1a71f1319b4021855f002a11b436882930e42395a7b2c01920f1069e6b58043034e198464b8ef78cc21c7c76dc5af1c8317e45d3c51109ea14fa0d3c0430e2a069a401c28b051a0c4a0d3cedb034e2874516854314c6278402185871416199c4d78803206a297a401c0430cda3b8488541a79c8238a48128e410086069c33384a323f6281c22d849c834f38a47208fef1db6010c336850501d71d3c1ac91fd174e37dc03780eb061a0a2c21784371ffe06bc0d380ed20ce007c4014e419db63bdc5098a230086390433385871401390652689d7008619b44d28ee11c813bde0218ef70cce128c7b0ca291432161c5034115822a1ca277bc0431db619b47708e291de31814282c4a30a093b863a7835923fa2e9c6fb830d03d20a14149828b15421a3c349842f086e3ddc16084d7034e005a76dccfd1d8f026c52344f1802e13c2728c58513a914164d58505238a27ca714d03713b933f667e91f923f6128c7e64e278e2a161c5124def9bae1e448bb4deb9402284c6c1c587144535e62c389cc9ad71c540214d6994061c548154d4da04a275a698c1cf1d3933461f889ce996f161c50146e78dce285a62dc32f138d31460f882968363034c0d84c438b723bda618c2f107323af41f18f94983f35ac5154b3d967a1ce2606ca55177b27cc24d89aa976f0ce44f84b9d90f616c45bbc29116a3059403a4afd8816103414d817115f92c0627791a095ff084c80d4ad18f4e067a558c1ab0bf52a9660689d913ba1b544ed4a6f8c1a33420d2c1a50bf9249626b891087b72abc14383da918b236c4af8a4d13ae06fc4f648879d0620fe0c4819302510bee17d82d290270d547284505a01e1412258c5b120ba061425847d385be10b23a2c9e1143a28b42a182f10f1d1b86695855e8c8313fc2af452d87322ca43f58ebd06f21a5c6f7450585e22012278c019003621b218ec641063a1e3a1f3c59b14390e8e78c872a806b136401a429d820601020e0cacd184a1b8476d829d0e0506c606688c482ef230c621405ba232159a021c177038219a43358043149e016c49881c100862924527866b0cd205dc02d81b1149629bc51e8a4d09420e8c1f389bf123e257c63e8cf51d1a172c86a82e907ee1c74752876511222064566844316090f9e1e58ec70e710e8e0e08043149206c41d18a4a8363010c0e081771492293436e81b10d861cfc2e2822315e506c60e0866b0cd205dc0218a4f00b628f400a859b0abe284a02dca49149a1b7448f895f0bca016c52583e7131206c44df834b0e3a1cfc4488acd160a2a9467a850d03060aa43b1857305d23a920d8c1b109d30f2c74441b199ea0f848718b3f170204f40d843e7907e0e8e5de89ec836331f467a85c507c2438c73a8ad50b5d016e5248a4d0dba016c4f6874d0362117c57941b18e9a00546288f8880b7292452686dd1846275c02d86c304461714740405b802a31447a8404380860e8c02d8a5714c2264427483e70746010c259805b07ce06c46af42fb90461f420d8c17703621d342e2840083630e8c02d81c107ce13c46318a6114ba295c36e8c8113ea06c417d44f180b629841f383a31322010c4e38177038219a400a84f1124a30c2278ca5d0d32295c36e8605125e23ac2af8a1b09e21d3439d8ae1077614f428089df09820bac5b188630fae213c3c88d7710ea2bd42a38d610e7e1d0438081d50eba2002278ca570dba27d417d8a5d14ae1b7456885d310f206c634c91170ba613042d88b6302861f5c0d888751dc10f9e02d8a5714c20e8c4c8804307ce13a6522859d14361b742b18dfd176d117e558873487cf016c52b8a610dba010c1d18177038219a422f8a8f0d860f9c64085630abe23046fe80df08c627d42d888870b8a308c3a289df07c210721f3c5d3044632dc1f3445f82ee016c52b8a61038219a400a8c510e7223047a783e79ad227d202dc05b00860e8c5a8898b0b4628542b18dfd21fd016e02183a308be016c2598b3280b70704334817700860e8c33584a107ce117c86f84f10d2e08842f2852d1eca) (ReplayFast.packedGroup 6 0x17147c6852d142a28944b18cb68a5b14b44b18ca900fa198c24e8b951f7932a63028d8292c71d3c03e863b86c632a2210c63b1cf5104e7138cb90b8a108450a8a2513b2150c175878f1096333c3a7896314b2430c7908ee91d1229245298a55052a2b846928bb109fe13f42098a0292c72854512854313b20e7c175878f1132258c46f892314aa301c39f872d1d9222c43a184f30dc6342a667ccf313dd108671385c51d562e544ee44138baa180c20984210e46199c6b485b5093e007c667436986d21c8a755d1271c4d39e60278e489973389c65c90149cbf23a43474cb99be60be465c8dac9ca3005c00d8e509973325c026866719ca178c0ca818b1971220e00b801b0032220a72ec585148d394600c889c9c7713f42a04e278062387e52b8a611a66277a708c2df03e229ea6f7c46f00e937ae35781dd15e92dde1d38b769b63384c708414b803a052a588c34f1621034617480d09b170f2479a478185de1e025d5c74d1d122eac5704d858146387a6bdce790abd35e60508d7a98d321ac634414b9e8e052a6b4c5f31eb50b5e05082d69ab70d048b64d1f87f63d32688c18d20c122be00d88ae98531a2477e4aad84ce2ab2002c2f9000907fe1fd81fe846701cc1194bd185d63aba3c0c5470f012f3616f91e697970bac8914711880e1c42271c4e321752ef617c906e973b1c6c88244d5812e13524acc4e31d55112e225895894f70d8472f4905813e028420843a38d7618ba04dc0b11e4900c604d8a7b0e2a325c04d83a30062241435d862d0c5e11bc5ce43a38e2a0e8a482c5af1da636c21d1c09b120a1d248bf89d913aa0e8c4e84bb189f21b3255bc1f50c5d276e28c84bc920b100404d44b18d3220ea04dc7150135126e3a281f3049a092416e821e81d7126c4d1409b8062026c258835901d621363a787229063152c5e8474583da3972258c09b096203aa282cfc5145912c62828a2509622742282c031093a14b46bc80310e9e1412296ca15143233445aa4505909a23ca068c0d106622ada075d01501d62894258cd33145103ae07584b10b0a34cc52144b1964a2842075c0eb14290e8e4ed85c718f9026e4a2809b13b2272c87389dc81372ec4018809b0746241425883f10a0a29544d382f11cd61ff4614852c8a0b0bc41f88c230da61b7429687e1177912c60f9835d1cb90e8e1d1809b1df212c428288bf128627644819003139626c41f58bcc8a0b2ec40188505179620c451445059e323be446f892312c628544e087451b0a01f4196898b0a0a23941b380f30fb22fe418181cf018e18bc09281ab18d92f2e5e5883113892f2e5e585431df20f9441888e7125625ac5e6c32d11ca1f8c3c8863b1a812f2e6998a1889633be45e588bf128627644819003139626c44ed83eb065a12c25e5c905176336245454905a1be308a3eac3670e451d161f28bcc8e23344c19b897889631c4447243a39d8e356c1d18c96890b0aec474869287470e8c5d88031013612141d18df306be3cf42d8812d096227ac4d1839918ca421c24d44b19b1616e448243a38746273a242d0151b5a1d5465d83a3090a3be42ce84b08e2318343c844b19e32235c48d895b13d635a44de4485930e25f4258898287471c44508409b8e2a0e8c52c809b00622f2c3a78a510c0a2784391832b06b20d8c3a289c9090a26bc3ea8d1e97970e8c4a2d20714b10e8e38a83a28a0b0bc41968bca893b1d3c68843a381360e8c3a780310e460d641b1894487470e8c5248faf21c61d021d1d02922560e8c24e8cb71449127630283a32256128c28289f31c76281c1cc82f108b637bc24e43a3813600c41d18deb14aa27bc3558ebd11461db473589a706ce38943914deb8746026c0188deb1de238962d785b107b23eac0268cb90bee12fa6f5c3a300621c8c1b3835f202d0e8e1d18a5513de28944c586ab07321cac44f87e315b52f361cc82eb16ed2b6e178833717991416251900e874747e43028adb0c0a44ac1d1835d0a092b6e89583a315b616c26d8c3d9096a113428c849e8747150c77c8791113e0e8c35589f3131e3b144e24d798b1625ea6b5c7e311c935a61f28b769a270cb4198897c8137026c67ecfdb148d026e04d8a150e2a2c3a04dc71519fa026a64dc79111c92f2e47287e317952dde1a180d1166f380c4724adb81da0c3c188904916ed24161cc8b371a0e3192076c0c102c603b2388ca0d13ca12c62e38cf2834f0d6439140318062069c2b185b10abe058c00a8a8f2109069e0218031034e12c43a487350e622cc40b285b08963010c0d387151fad069e02180310962069c3a487350e620a5438883d502d217f2388c73515b62b820d3c0430e2a010c7e384b10062010c3888bf5120a3c840d347118e2229525facdad13b12ec672889d0920b36b483589d11dca2752388c4b10062010c4ee8a4d138a26ac807860505d61e3c42587d517ea241434b8ee913e512c6018804317623e3c0218031176212c450a8d6b0e212ec63a487350e623c3465e4a7b8e921002258c043006219b42588a7b15a62ec438a81a697631d2439a91fd19792b4e3a5876e94f7437c8c148818b0a27aa258c043006235ac6d78f210e923ee40d3c1a721ce272a0d3c1a721ce27aa0d3c83113ce36241f88c9a8063069c3708030834f069c01889d9008612c451f8881138201f43338d688963))) (q (q (ReplayFast.packedGroup 6 0x24c04b8963011e084c0f3904092c711947ba8963215d2a1601880ab0bea3b6c33085b31d8a09042ea8ac3150a3bf40f38f5b15be18cc616846f1dea01d277ecc4b15092b7e7ad8ade950b2a1423280909d8b3b6c0d0c5d7028606822d9c8ed048217542d948ed8bae3bf22fac0ab1db600c433085f51e0a23b404b8fc71fae007c0a2897f1c860e3c1ef807109ba3b127ebcfd704c20e1c1c78c9b027a2b7c3174fc7812e09945a182bf1f8e0c7c7eb4fc79f8e31d27ebcd2708ca023a7e3cc9b208123b63308edb1e0a087447685d515863e3485988ec8b67135c2d94f8d9f8e3f5c773846508de18ac7c680909dcf3b9c3194fd79dce18ba7e3cfc70c6618b47ad912e9f8f11942378091193618bc7c6cef50d9d326e47a8c9b225d23b600d801912ba005c4aa90e7004517d633080ab009a1f541b388ed01263a0c2fa8ac3021a404a476c2e3043e079c61688ed04993b161c185b4962b0e241c3813d028a2d8458a4b4384ca2d0a73ec29320e9394678284029ab737744aa801b1ab62572417c82f0805391646389549ab7356c4424ca9852607f25bfca2d143a2724068899283432b0c084819903423912120c9551cfa3e047288d671d8a3792018c0ab0e3609042098eab19f600c42968ad31103275c4ec89dd09462782018c0ab0e36104c7558cfb06b21d3c01885d70baa17147e38051163a32a4847888116fe28a45f38a26910322047c68fd7056640b421b81ad18d93f5e218842f035a0ad41578c6d0d1d3e3620286fb125210ba440cdf7078e134435e8f2690fb0b6c8f54241815621f42ea85d71f1a1d3c4618881115e44ac1fd90911cfe09047dec58b15d909063a7849d06ca06bc741866d048210d2440c0ab1f1a21f42eb85c511023ef47e3c49d06ca06bc741866300a53ef63b390e095670d940d78e82910302ac7c6874f14ee3d4c4408cb506b22c7c0ff81f51ef20c3c03a8167086d22067c6887d14ee3d4c05585d70baa22048de90a30b5a0fec1c6801904be2aca7dcc25f18da1a4a7c8c74908bd3e364b1887c9db71d247a5487d815621f43a78eda9edb3dd431684f900e93bde1b28f6c9d5f2bb42c58e7f9d5e28926ccc2e91cfd2bb64c5898f094626222d9ceb3158644547c685b290fb02ac6dd882f10fa44ac8488aed1a5b3e248604aed958616bc85982231f1e00645568e530522447a43ecac3015636ec417887d0b5e34b46cc802103da3bdc5764d9989823fe486090df174a3ce459d860d0d3619f4431886117d622846cc4d2d815636ec417887d1a5a42dc8578ef71ee921f643e8403205a225e35f822290fb29dc56191a923563acc43e841d027a31b48978d5090fb008c43e90e7112d3e265d28f3907d63e227c7ceb31eed389e71389ee9f13128c4f64f8581321032559c68915653dd631982930c593d8686f88c69e0b050c7c24efd9dfa050c561841d01193bf604980951df936ee3a487350e623d3c27e85f8955727044e48f05137d259e038806f0da1249e471892712ce2aaa6c1c8db123e257c55541c7809a29ec12588a7038e3d041c34d4b93920ba44e4899317df0cc45f74cdf843e092a075c9d501d627aa4c0c13d12ff47bc1c645a78b3a36ec4c3459d8b4e27e42ce897e8b4f16642d3898096ef0ba45bb4cb9897a12ec27d8540981b30344ee4cb78646343c89245518aa20c0a654c66306ba360a5dfc32d177d315e201838681e305ac07840ab8e2a02aa56fc29507bd117e22f8730910330247c685b4815702ac56f8a23144a2204654888f23f12b7e055888119522b7c58f90c3145a352c5128a290dba315c5138c1d196e227a62bca771f1e46aa56fc0ab1102430c5068d4b19522b7c4dc47998f321cb256fca21218628b4512891312a6233c5148f91144e183434d8c57183a227c450889917d6218466f8be708360a942e585c90f0e205c174878f1596110c32240ab81562204654888f8e96230a055cf61110202ac6548cb503ea3dd47c48881218632a40558b1f196a07b40fa83b51eea40fc0a28cb91f7a161446b891b12b6290c56f8a41111e1a6c831843918fa0bd4179800f0b9e3e9c76087869eeb29dc8b58df281573ee47de80ab1ee93ef651f8a551dca294a055c88121863ee42c289bd11ae246c4ad8a431482291c34d860d0a860ba467a8c7d0f22398c1fc83f70b9a227c2df85c101553ee665488811f2329dc7a991a91f1f0f8420d4f8d827a31b27c4ca151eeb28443738bdc9ec70bd40074f6199fa16148954add95ba1b427adc07100de1b3a7a6ce6100ea04f481f435f86be3d1a53bc6bd14ed3d1e7308e65061e07d407180749e6b18d400a862e9e1b120c7ba4e818ee21ddc02581d7045d326e09e838e88430ba41968421193522067408f0d11013c668738a249e1b0fac20d4e81941a28545088a190dba171c74089e4910322044f34efd89b243d2587ccfd22562c3c524864923ed2c3e587858523f13bc63a1873f07c23ba63698bba99370ba41f5832d19353b8633087229d8f10dc15984309d5f47e45114cfb9d561d3c4dc89b70b0e26d431d8cfa9d5714b44e588a9006139761ae86631e79389e89989ec995332a45344d8383e61d14158c24d04920ac410f4ccf9bee0c340fa916a9973397450e4cb797d642c2654c52d2029258e2e28eba8a5b449c01844139c4e171465c84132142) (ReplayFast.packedGroup 6 0x37f44648a410b1e289c38b8f918b06010c08c84bc98af157c2b18c4509ee42140b18095012e3d3c5fc8c569f0711bc616417382ea05cc1914d5f8b8a357c2e28fc91f223e0c8a14fb38b4a281a7c8cd8f0ba605dc33b8d8f0ba617140bb8be70a4105de3a681769f073e0c521858f1f1f1c5c5144f8d84a61a0a7c1c5c50e2e3e0a7c4cb9112293e0e5f3909c9eef196479e4f658672387279fc45b14350cde19b89909e2f0a3c14a84329e0f006c7b24e358cb238d2005c171029e002a77ec5271871221600d80170032221275ac6b11d6936166c28c389def067c2074e338ed23cea6d8ce131c6636c2774c33313713b9e098837c84d70a141354ee183e60d6c18642cf859e1a7c3814edb827a2cc2762c5891225116e504845b149d3ace1c88dd2872b46cc1658aa9072a102a757c39515513aae35d917107453a4e21784351ea637dc14a816907b939f65208a3d137a2c644d14aa38e6a2a8c3984e79886604842174e59809a091a728c93f190624ea712c36f0859382e5288b6f14b10db61b6824494e32ef453889c69beb0ccc19f89789b77297c5318a6f14b135a60f88244975b0d845d64d5b8a4e0ccc71f4d51850610b2577ca63138a0e7c4ee443d887a2bbc4ac4d2da36232f479f4cfb891e113a673c42308523a0a65fc22106d532ce317883d039e05741834c9b8d863eca63bc1eb0c5d30b659880750e720a443174bf987062b5439c4bdf81ce0c525bfc35b1e792a8e6318aa2962b32fc39a4adf94a227245ef89ae85b70edc16d842c95870ebc41e4a95874e374a542c34112ed29de2c88a2893031b543ef49638b2a281a008c0110abd23f62998b191c621c02476c6f50d2921f667389dc8963181c25845f58fc62efa2f9c3eb13ed17be36b8ae88b671cb4355904c8a5b1c4c027450583d21be20ffc1ff14310b8e4fb83eb05c5104e12d838c86d31614513431f812e02548a985ae85cf0ba44df41ff8dae285a078c48f08ca23f2068c66706ce3962027c715006302ac38d8031009e104c7558cfb0e9e0d645698ee10a5a2202027c0ab01a21d3c018863b009e32d41da835903fe3de47708437061e2d840d780ed0719013e05580d10e9e230c018804f07fa0fec07888af0baa14ec2fc40f187f60ff41f0874f1dc23aa42ea8fcf0032005c4ae8b550045013e05580d10e9e00c431d888f009e03c436482e70baa175c457831f06d200543908d1f1ea614043018e0b1ad10da63a7863b093a39e218fc53d0be63d4c43e898100e90b9e06880ab0e9e00c4447804f01e21b2437b8ac323fa3d4c2d88387028604f4453807522de3eec7bb8369115d03c606880ab111e013c89588ed01e217544578265063e04341c78c8f1dee1412120caed132503c6055803101a21d3c8fe91bc809f02ac068874f006218ec330849d009e03c412085d50bae392429e85f31ea610cc1c382af05060b9a120c74f0cc218ec8fe8f530b623b9c1c3813d08ca23d403a8f131aa103c653b91bc81a30344078900b01563e4412085b30bea3984368806f0bde39f22fac4d122c2020420182b90d29090653b85b30d7e3c5c132868922c2100a078c0f101a217d458a83c11cc20ef488582411a5906867b081a08483442c2688e931f1209042e290af1eee3ba43a045f581e2034405580310cc23b6c2fa8a85152a14f423784bf12c6013a54ace61152a1b3a542c62f0c5a07b40fa846f1e99258e86f866106be01c42378f6d196520be306867e8beb29dc8d542e394c6232452f40f181a202ac018866706ba1c8c72e8749225603c417185059d5e14122d9d02d219a100c2eb822281e3034405580311cba199c1ae87230e9244ac07885b31cba34b22d9c0ab1cba199c1ae87230e9244ac07891ab00e6088c210c5c504833e243a140f18cce0d74391874913ee0fac860866706ba1c8c3a48a2d11da42cc2fa8fc481a303c41f090c1015600c407880d105c616cc1f08f9122561f5473f85431d76090441787411b52362454382e9074e227c3ec87e30f222fe4210860503b6269a417c697205909062e2882e81a316cc01880ab04823f2c068904d03420e9c78345b381e20f8405590c107c216cc72847d594b23f343a045b3a05a31b409e90b485c701341b3883f0806025c2fa41a1a26627ba078c0f1015600c41718241225639fc0d08fbd1ff10686055803105c609040d0826501e231dc068ce7f225616cc5768f8901a227147f289c085c70684049809701e200c405582e30bea442c7c48ebb0b8a1f54860442193da292446d891f12be10844df47d584ca0e1c5618eb3011e326c66b8bba8beb199c02687d506ce39242fb8e8285c702ac3a48dbb08be171444d41a1815600c4171824101e2068445785d50a7617d41c48cf10bf517d67c185fa8b6727dc1f58b7e86d314ec245915321b9068612081a085c703c401880ab06d20b8c10e910b1f12430447688af0baa2b0c2d98c7504ce326c0e645b38baa3e3a171c0ab0cce01343ea836705c63894894821e86d31d246dd845f197617542eb8de50032005c6ad42418e921cd41e28f4f0a7a37d2078c0ab0062198476d85f501e2013c1b48241012e39242f88ac31fad090607885f501563b6c01886610b66087476282410baa2b0c7c645b38bea02ac76d85b281e317d40188661150a024c0858963028a0314078897e92c7)) (q (ReplayFast.packedGroup 6 0x8c389804f1891008e00c80170036008c0228ff10e2e17145ca895c808b19ec0938019002e006c0118045007e321c7c08269124216242cb889d1ace2e446f288490e3a39240d7888b112237740918b5916b62b3406380e510ce0ba425d84b7060a14f40e781db00ea13c432b8c6112ba41c4442484992aa19ec7c085971ace006400d80170b12227409382e90ac6031c0728dd3152a0e441c9889510921ce42018a8f192a0e1a433c45108e230544364127824e0ce44aa41278656006400d8017007e321c19e8867067e0ccc6b38de5024e2e8402080e708f1392600d8019002e00fc6438f811242165c5d08d66834f12743a781a71bf9390e037825f1e5d38ee35f8f149bdf11fc2c14ce7892a160a66fc3551e79327e0748d8c8c771d3c31d4c6f86aa477261fc4ff15c12f360ca8128966f386c7254397872e3aba55eca1f0b2226122d3c5a7142102061c68387031e0202496c3e1070e211a45bc6d321b1211e1f89124902724b450f45818b02283a37bca1f0cbb27f431ec595130918067218abd071114de7a783888a4b1d0426fc3eb13d1127e89a807489371ab476b449383b61aac70d443b8876121a224c5d91ee510ae1d38b36884b11b42b442499b022bca0fec1950bc504367088dee8203092c12482df03f9034603a8b3118dd01060208361009a049c5d08bad01ce03640d18101084a043421580d1187e32e2068c041009a0d8409380d902022eb40d18425021a10ac0738ba1187e01045d6804d06c2049c06c8ba101ce03440808425034604342158045091e126c587442b8b0612347f84425820201047b984251c92013432f8493097a14dc03a81ef05be29ea212c09700822eb40d18361009a10943338cbb19ce10ac7ec8cde884b01040268361024e039c5d08a6882030344026810119ca199432f8667008608e651d8a33020728c42518a36820301045d681a3009a0d8409380d91742178c08688b7009a0d840208bad034604345d085e31c920404081410d83ca18f400c4103809a0d84020812701b2039c38b81030cce010c4234103893639b2080c5e300421c5c38a85e100860ac47d0832681a301045d681a3009a0d8409380d901ce39245d083cb084a197406881030202439403a4103891a122c2f140d1820601040268361024e03640738e49084a19745d681a30916006c16e848d174204344a680d114d1043602683610082049c06c80e71c92109432e848d17422eb40d1848b00360b741e58e790e9629a2081c04d06c2010409380d901ce3924212865d07962e842c1810100ea07bc16f8c3f14f5040623084b70a6e38ec39c404186c20134080810d0cca199c02188131722040c724844907961094020848d0f7a0c3408b81ef047201d421684610a4a137c25b4449893e1124292c813020a040c080810d0cce010c724814906c2013429282dd057a090c5e681e500ea010423084cf1e591496643840509220ed41c6825f04ce01d40208461193d112624f810d0cce04044098665172204140818361009a1b2473b80410c020794829844907b218f4643912b208e1bdc29285d9195539de7248813172204040868667008619940268021091a137c25b84611bee01d40f78bcd21b6087a724c36101c625260d4885a89bf414c22784f50a22137a24fc813020a040c1b0804d1292180424684b71f3e0d84724885b0352127a724c36101c6045c7e246018082079431e8c87092212dc29b86009293204c082810302020d840268949022e06a47248c87093e118402081e50c79392604b8f430042118410f8bcd00e925264098b91021a19943338101020a0d84026885b01c63f1423080bf03ca18f4643912b208e2524655c59b19f925262ec8ca490272e44086866706c201344098cab1d05204e08683610346216c07181931f8a06543338ca514d116062a18a1e884b07941e58fd0821b04041b0804d021a025408281a30936252421280211ced10961b0810d0346216c0718949020a0404026849b012a392415881ef061601d429e84fd0e722c3a086c42502020d8402680e701b2038c08b8813017e160425d848d0219204e01081e50e8a2e5c00c810d092239b22c0c0bf08c237dc03a82df102504061b0804d0cbe3ef40808c870926160406c87170219040632f8361009a3e6c08081930346023442d848f01c612f425d84fb1f8b37dc3e980749f7b085c16e824a9ddb124c29b84b892733bb451d481399be194604b809305ba092c4a6842c8b030d84026885b097a12ec0d484fb093f37dc7cc8074884b0d84026830f093e092c212885a893f0d8442d836106220794409804d035e068c093804d093e085c32889390a6e12f224fc21f012e32e42c0849f003e0432561cb5918362ca43038c3b17862c045614f918cae18b26ddc35919b9356e3a4873098af0c3c73280e9052601d228cc04f13a510062a78d5f0802297c531903d14a21b5c46389f717ce315c6ad8a470a32264c19f85ab15ae1c7471f888b0a0e1c5c3eb843d1b75356e2f585a91c7e2a2c4c9833313c211d44e44c579fda28b42cb89930a3306bc5c885fb1ab62722200cd5f0b6216bc62b81771da6100452185a90b4a163c2af8563131e281c5148c450e2e14647c844019abe16bc20085b118ae05dc769855f0ac631146b284f7210a34ec28c900505263c4c1f084191cca) (ReplayFast.packedGroup 6 0x3962104c96b1256239c2b180c70036298c3a48010824f28dc2af8209024e11ac2398715093a290c3898a291722019c03a823118da3eda118cf3518ee0a440f88285011a3a7c83d42098e2a28a4104855f08a20404503871314aa28dc00a8d2b0d2e2934364864704610ac638a8365035e2acc5e6890c824f08240938101140e127438a9076838f35940e342098e962e22093c71302021c5438f8a290412290c0d78a370cda157c859812684131c4c080820917ba1b4c51b855f0463005448e8a66841319b451b41c7923a299c346410197c228dc389804f00ce0d9468b8a4d1722271452a86050a9e1284087896b1256239c174820916522d6c4028bf71356219c31d86670e2a1d2c5218a2914c631ac2a4854b102a361c08091e10ef5040602689c5021e24ac4738795001e03540da830702020ac47fd8aef0462071a6c3c1cf03aa29ec00782df1fc21dea5fbc2e90c0a0cbc5fb4209946e1c4c0278b91138a0ba45f083650e2628dc0278d17149a128452a810f12d624ac17c8209135618ec02686670e2a01ac5218415083628a45ee8ab907c21b4c7788b43043e0402104c8570fc21eec105832f1ad6082413487f51c5d35ae105832f1c012f8651b8be113e61c4c4b5892b11ce013c5c88563138a031c00d4d419ad6350269dcb91009d2f866c38a630e26276c5c487130ad61d2420a8a370abe2e5c2368f4f22a227725cbc88f0ac603946094b89802228da5bcc2e903b62f825abcb790601276e0278a368cdb01ac33644b38abe158c7d1846d0df101ae296888f0d92456c296806b06ce0d74259406b8e2601ac7e2442183c60932185ce7f1f6e33f2035c06b0a5a158c2af8723210a3e8c060830b226a3f647a6846701190c2e29687150abe3e8c44787130e9e39fc2288563155637f4174830b07be10842d743df9aca3114288804d13b50c2e81e8fef14be2944531907f14b22f9c5ab85731bad01ae44787130a5a157c38a8e7f08a240f47f7806b14be2944531907f14b20c2c5558be716ae15cc1748dd6861714b4447855f0e2a158c5c890851cc211b47f9406b911e1b242968fc70abe00542b190851f46050c060806b17220d7418591dd1cc234ec23684670baa01440468b97002d01ae2968fc7111e1b242af80150ac61c4c81e8391018e3e8c0d3871502d62aac6fe912f07be1cac1748367051a227c035824d17d60cb40268b889f8f1c4c7e2c88f19fa1c5473f8fb78b8e44e26e7cdcf0c453e961f589b29f3f01c463191b0911f223c2964d7b82d60a4418583d4911f35ec4478fa513e23e7c3a489eb13e61c5477289e69f43157c2b180e51f413e963898f609f4311cc5988f509f3f00442964f8b8b16287a15ec2bd043938c64d98da9118d124e1a08a89074e124c44f4a859c62187a4bec07d13b10d3671389f6868f0d1c4be8a8512f10d1e1a68347068626621a6c9b3069a26527c0c07d12f5344e51e8a410d32290a4dac9c5136a26fa2d3cbed134116762ce85a68e231c4468989b29a4b36b44e940c5818a02324dac9b51a4a26da411c2530f92208c2714f7388d618d27a1c74d0e753cb628e844a9c930f4c7244f238b8e26e278ac9eb18462752783c1970bc53b5e06e808c9d97148c2f142e1886210dc15982e09d5f18b4317847308d607c40f380751c9f393c04646df8dbe3edc38048498c0a182c10842818ffe227c6fc8ecb0501025604a884888ab1d7422a8aa89cf31a3c28e86929cef1a3c34a84f909b5396660484f7185a3592725ca07141628042518a02831f0e341c3818f0805392663187329c8b14b45074e2d9efe158c6e180df81be0232704cf5307112fbe1748bee9bcb099c1c64ddd8dde0fcc3a0402383c6008c8a04db5931e165c51442c3802e08647ac86f5058500962ed8024973b2e748554b0b9b6a26446438d1714121c5c5854187830e17ea6dacc871a2e1c5c5ce4d678c5e18b40fa8cff88e601d261bc6d713192cce5999100847708ec4c88c37143522ce67f8a1b08f222cc88b8a0c99ff33fc23c88b30b3e445c4fd4cff9412161c2cc91871455337643588da99770ff41c34cb98de61bd400b4ca19e460ae464ac3fd002d321e38b8c8098c31b5c5304c158c82127e1aa8cdd1bee127a605c4ff0acd2e8627a868c959f04dc2da4a958416314a438c74d15c210c2378cb2914fe1d9455488710d6a0aac378872912bb13ac61c436d9cb20db2141c28305c1255652a911d1355248617889d0917b2a5c66285751a1d22be61a8acf085522760ea8009117a0c040ad8cfe912b19945bf4885807200ec05348838e7e0ab43a1486d8cca2dd2426c3591099219e503898f197626aa37fc6ff0821212604b840281231614507408f8abe158c27f86f8811b0244047808d002d1d665ca8a248cf7339465c44f19942284a140ceb5155101b6182830102b60a04036442b867a082c613426996f61bb42868642840b1c3c3858bed0e7a43120bfc6bb1c1101164448a9704160cf44488acd0c7e1c34192832102fe183c3218205166a164c07c80fb180a1d647168db4807f0d1447240238506091a00bc0171e0d006e1f5832d05d210aa00bc0451106008c00d8019002e00fc389871512ba3e0436e858d0b2a302c6b38ab31c89049e7d28f8a808b008c02287131a2e049c4aa88af0e960044624412780461c4c873895c808b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2acc4ea4acf9a2e273255ec71513a10a36558871513a2345c4e6828d200d2ace02982b0956327644ee8e2913c2274c4ec86dd01c242b254dc7490abe1cd461f8730917f146468b871521950a364e989d9009e34ec54d8015136227844e588bf1286240c6a9801a802b019c1b3888f172e157c2b19111151e35ec1ea8015051a0e8c126804d1ac92a6e07089e11c52198c68b8715093a408a36fc1d50dbe129a49ec16b151d219e38e888b16b224f238fc50f05421e0a377c6ef0e3d1abe1559164874b1abc1d281dd1c0d1f561f78c5c8eb31b9438fc3ed0e811c3e17780cd06091b7e385870f1a6911566ce861f0c3a075422a4689980e17fe683912c8b43158c0728dc316623dfc63b80da84b3158c6e180da84630cb46a041458c0a1b7a070cf21111d0236070808c827304e4046413f827e023206bc0d70119036e06d808c81b3036404640ef828a0232060c0c1011902b6056808c803f007c0774149803e052200ec01d0291042600e81088157006435d80ab01ba08c438a85ff0cc60964080849d0c8d09662d0863b04b2191e519862b8dba1492313ca0f1f1626122d0c5a1141d17fe2ff8ceb1d7517fe67585ff19f208d455945ff8eb228a2245cd4b143908c638a8c6d00ce345c05580190d7e31b435e86bb0d2e17fc2458e2d0ac6023c063816b1bca1c441188a3a8bff00645178019157916764dd807d13a5106e080898e868f28dc519841b145d037600c834701b9106e6b889fc868f189c2ff841b068e31b435e848b0b39189e2ff805307c20d1c05580190d7e31b435e86bb0d2e04040d483650c4e18ac3238e9308620b141c8816b1aae2fd473790968c8f1d3c692462b86ca3d4c38f82e08c4f0d1c2ff841b093a31022ffc66107c20d1c05580190bfe23cc4e945ff98da1af47a98c750712349c09c86468837345c35e8c6d068e122c00c841a89171d3c238c1ad1841106e51789fd0b1a37021a3c6bb003202ac26f87d5068e0f9e6c48740868f353c473892b12d6295408089c513560d1c1058d4084b3239c495896b14c604044e2898f1e7227cc5bb8a18846326ec5e889d281d707b40e640ab8156006426f80dd9a9e28da055c0ab1cba1af41af8e610d7e31b46dd8359196a480c58e830f0c56086406e86f90e9e02341c683890d12328438a844f0916325a055c0190d7e31b435e80eb1cae18ac8a292031cba1c540558df722d608643a78df2843310dc118843081d700641ac80ab946e28cc36e90d880b7211c20d401998da006402d80eb04322bc405542198e2603aa0b0c3e1086103ae02d86bb0032219c35f8c6d0d7a058410c80431c3e03ac5788b3316fe45ac8c240eb8d2e222c594872b0e520e444448a97193e2ae45998c4d0bce2dfc8b580ea8433016c00c871714d24074238862682c31aec00c8a4714ca0f9c02d8af118d9016e12c8867003205844ea805b1b59058610c8c6d00ce219c02d8aef0b52427a02dc21902c2219c02d81e7042a0734344911080b7219c10c805b1c9e31b212cc71302c1086610c816110ce006438989df198a1c5c7f5421982c21c6c00c8ca282c31aec00c886718da1af40b0821910b21c6c59985ff20b61c6c3a8869715622d541f08a9b06c20962558c6dd079a1f7c39f85eb1e292a6e34b81a91d2610c416283911cdd08660338c7e82c30064433816114c21c5420a8ab882c3219c636821900ce058210cc86704323814459c5c5157108664338161809e0862078c3f11f2d00666368897003203c468b8067173903c600c889702c2225c07888670432006444b80f10d76219c63686bf0d7a446c2f28697153622cc82c4a9b8dba228461287010e7e320429385c5156122ce2ab86970e521b746118e13180e22cc2df89e5136e45ac64048b3829a22cc5cc8a9b0b12253a54dc589107922ce50689e7137245ac81d421993be34cc52b41619ada286200ccc6d222e174c00c85b109b204ee09d808c8033225c07886bf10ce31b435e86bb0d2e445c2e990b31e3e1a242d880190df205940b085fd0ea622cc4768a9b03da368410c4a9b839a426c15e8f6b1c4923b60f3914a916717f43a9916b0bf6149c29f821906c2216a10cd09f19da41ec77c821913b21b7471f421980fa265454d89c081e3225c43380f1116623b426b8689159e1c5c10c4aef9f0225e210cc019043207340f681e721912b3e47686bf1e3d23b607888ed216610fc00c48ed84c623b2459c0f118da42cc4598acf13b522ce35f90b301e23c7c34480190432157c31581cc81e3219c63680f11c9e016e26c846b00b503c644b8aef011a136407888b295df31b444b8867027616c42e985c523c62acc2c48cd4956733443a14897912e1afc35e86f90ac614b24edc0171eb223b244bc5b10b8a219c3898ab890cf225c636813d0b6a1714433490d87d62792433c6891fbe0e3a3aaccf10bf919b60d785fa8ac30ba44e283cb1d12298452187ed1486298417489c50796396c2b045538e161ca42a9861c8c8f1194046423185663de2093c1010b1e2982080c71313b604043898a5512d624ac4738b91138a157c09389f3065a28dc0338f39046200546958a4d0cda18145f88a8f109e239453142318e2629545c889c5024e27cc51b82091e720cb44b5892b11ce08c453187551a821c8c1058367135508c651b80670abe0404389888f151e) (q (ReplayFast.packedGroup 6 0xc1c61e800705f2055486a8a4e82ab2ca41cf872d02ba301c2798029065e1fac1758815094e1d8465687a30f2e1f2404d8afb1e4902ee05d854f16520e7c3968c0709e622c41978b5b05f207141f9802b02aa08841a48dad14d630ca0aac1c507e62ca460386ab073e1cb44588b9f0fd605520e2cb29000e301c34b86ab073e02ec2a78b5b05d628e45278c111b9102ee594832f000e1f144758a1b1b621f043ce8ec9073e1cb460387eb16b60bac00280bb038a0c1a3e2cb29180e1aac458839f173e1cb43f583f3000a055605d815517962bcc0dc82c70f8902ee0158b29180e1aac1cf872d09e622c45cf832f0fd60bac3b08cad00ca1e8c3d887c9100a078457980bb03723ec257dcb291d920e7c3968c070fd60bac2aa80cd100a04c40bd8afa87e72ca41cf872d180e13cc4588b9f065e1fac5ad82eb187a0c1c1a5802902ba1d8465687a30f2e1f2404d81c58aaa03344028afb07e60fd40e28ee695f744b45c38bd103892bce1cf82eb06f62f2c15281bc9503162450f497994321aac50947118aaa20f2296c92f11d62a02032c27f1f0e01921a0c37906fa05ec680400796b60e7c175852d1aaa001c1a0874f0a5a1fac594839f06561c8c38883f1225a093c603905f0d2e1a4c347855f22b63cb2388c74f06561c8c68b866300a60ac44bc43418a5a0d045ad8b2905f227cc60386ab0d2e27b46e18af300fa198c317871103ce2c52579c2f915f6073c3178663179925e617c89791bbd186e1f88dec800f0cbc3f58b5b16520e7c603872d09e6001c89d88151786290c20d88e70b7a32b43b087c90f4631941f88331225a2bec6d58c16800f2ca41cf872d180e13cc34b852d0a9e0cbc5ad82eb0c36235c51e8a431162001c3318cb28c371c4c594839f180e1a5c2968b5b05d60dcc30d8d17000e198c38a8d911822159c239846b15e62c3c3178cc31982397a579c52d16520e7c68b87151b220bac5ad8c070d2e30442b387eb18ca04b47d1461b94923ebc1b98af28a5b14b43898a33068734cc51b434196522ed43f583e5170e055454384f3225a0bac6f6832f16b60e7c1a08029016232b43bd87770f621f243ca879d0c362ecc5448ce9187a0d0c06a8555026201fc0e2880499d306e467481e0976728645d9841a99d32ed40aa82f906e6088483d865b182f06f45e8c07f0261186e5948a87176a13cc3f583e5170e05541758ded065e0e7c5ad912d1aa60d06181830706820d0c01581b9083632b45448bd0865f0cbc063861a865f33a44b7807b00f201dc02c805500ae2d6c594839f05d60c0c18381cf12d60cbc49d87130a9a128c4af8c070cc6305a674cb5b073e0bac30d80c7228d186e30d8563129d30460638307039e3cd23e3c59312a5186e5948c110a9e255c30d852d12dd186e5ad839f05d6186c2aa91468c371f1c175839f16b6186c06691468c370bac4028b29180e01e403b80550fd6186c3d087c5026207145e5461b85d6201402b8b5b073e1ebc03283331879019630d80648f8f2ca4603807900ee01543f58b5b073e0bac1a483f1060644b45c380cd0aaa04c440287a30f8e071266bc39917fd32d645c8016994703bc1c64ca1a16e351c2da4ac182862b0264fc4b7097e12540214c9787f60aec26891bc961f2c3c79a443f887e178c2d74c7f8cae010a17bc60b05ee1e3a5e8c7b103c119c626886c10ce12ebe148816b00e92c3e0f381f100ea04ec2d84ad38e2608e206ec71301b923a65f88a4881bb013c06e8a368edf1ad45d7918881bb037402788e88c4f0374313874f0e26013c3b7823891d328c45f88a3a8c4f037456987150e262c3a06ec71501ba14b43134525931e27cc56d8a2886bf14f423784be81bb19842928bd10e260374027862f0c5a11bc232835f0a3a1214474809708952f4638985250cc20374027862f0c5a23d423784650a3907ee2b1855f01ca2a3c0fd4b1581b6158a28ec68f0d26147426d494599ae1bea008c011009d23e634b86c90da239fc037829305120a54189892d128a0e1c040818f071a410c47c8093018230a40a44945851a25141a68bd11d79149658a85250a9e1984389849d009e1c545178ce92271149658a854f18821c4c0278524962b345c7224aa38e922a6c2af8b15154531763a4855f0e6a356c27f8cbc859b0b343598bd4989b28dc36b8a3498831c4c86f4c3f80d22a2a562cac512fe16c42da851b002d2b160a18ac48427025c109904098431b5c5b14a7787960864186420993e614b4104841b14861c5453b4b3d8b26278a04dc0d50012026a1e9cb3d166203a41e98d8c967b30fc6108b3c987f159c610c473236130365c08c9f16612fd67d287408927128c24989a68bdf298c2f78a5e97e3128c5194be187220e7c1c3828c97b71aac75e4bd18732227c45187e30eda303420582d117b625da4bcc32f067625e25e6c07d136517fe2ff8c10911b0fbc4464b8987de3e1218dc31b10092dfe2ec85db002d2dee2ef85dd002d2dde6d6828c8ddb1bb40c6801c8ddb030c0c68148840f2dec37682069683197c0214b1d8cb2010a577c9b1051a277c77c9156957b0ccc17487f4856f0ba419983af056e2ffa559c3eb007d2ac63a48dae917f18bc0fa81ed1c590a36389828c8a3317345a0428d8a3227644ee90e713960a344bd8ab11a2e27342ca8abc851b0a3455888bf1a2e) (ReplayFast.packedGroup 6 0x1de79189bc80b3099c12f813f026a133c03a4057884e092c12682151e8101562d98728802b229c654868e801b015c02a805900ee01e403d809f12de0bfc2a6800d12e6255c02780151296345c1be4015802a0d042ca8952802b0bfc04f896f126e0cbc04f896f013a24ec1b3800d12e601dc03c805700f6015402c82ff0a9a0054391866306f9005604f896f001a25cc1a0895300ee01e402b807b00aa016417f854d002a1d3c4b5895b094616346e3895e802b0bfc04f896f12ae34ec49f89471aa600344b983a7065a24145af8ecc801b0bfc04f896f013a24ec1f9895701c2223c006864f126e34ec5cb80151e9e1cbc2b181fb239e036a327c34112a6027c4b7895707e6223c00687490b22256a1f9c2ff013e0cbc4b7437d8caa360a1a0c09f0e2a25ba17fc09f07e5028e34c8e3e813f01dc03c805700f6015402c809f05fd02860268361035e321474181951a41027e38b8953013e164c4a5409f8142250c1f8809e8143028c1f080a100ee01e402b807b00aa016417f40a380f601e403b805900aa015c05182ff8a9a25ac1be82fe81470d04050c64f013f1c5c4a9896b06fa028403d807900ee016404f80550146015c2c4894f1a2e2d4c6c1871d1122224c612876d0e12103c34b86ab128e40144b9464f929601ec03c807700b2015402b859312a61c5c2a68b5512d50d061be80a100f601e403b805900aa028c02b86790682252c2c9864e8cf30df4050807b00f201dc02c80550146015c4a785890c9f254c38b854d12d61b74589871c86830fac4a3837d00f601e403b805900aa015c32789730902256c4b5858f0e3a254c4488717184a0d02327c05700b201dc03c807b00aa345c6c1864f12b6163c33c464f80ae016403b807900f6015468b8d8307d6251c5a98f530712193c33cc9530e2e153432ac4a312d5193e04e893b0ad6165c7d58c85126d04e609c80748c37158c2aac0e51efd12063a688c288431a6c4c0437d86fa0ce44a3437d86fa252c2d5859f126e253c1998b91127d0df604e893b06660cfc49f8041126d09fe5a9849e813b02744b7833d04fd0d062a680a101461b7438342ff8dba38f46b1427f813a25bc3b582fe813b02744b9896b00ee01e402b807b00aa016413f854d12ae038444786dd0682251c611895f128621ec3388f4e868301dc03c805700f6015402c827f0a9a25ac36e8d6318ce21da04ec27f013a25ac03b807900ae01ec02a80590a9a255c02784a31a2e257a04ec71512a625ac13f894b00ee01e402b807b00aa01642a68481013a028c36e8d6310ee255c40d804f0abe1144255432f809e255a17fc07700f2015c03d805500b209fc8cf854c84ff0fcc13f81cf067a155213fc71312de0cbc49f834906fa25ac02b807b00b201e402a807705fe249c1a0865704fd0df64b5834900ae01ec02c807900aa01dc17f89270c360d0603d807900ee016402a80571b06320c5b28b18865f0fcc19e832f06821082197c2ff06fa25cc189839107960cbc4a3437d80ae01ec02c807900aa01dc493871d11162ca41898391173e25aa17fc2ff06fa1c4c4b7871712a60cf42aa81cf0b12164c1a0894f12962d4c84d4425884a37da30dc0a10146155438e81cf112218bc61286ca86fb251c389837d12dd0bfe49f805700b201dc03c807b00aa0bfc6c181db0c350bfe32782ff0c5e00644ab464f927e073c30dc3f30692155638e8b0d1b2d108638b895287e71c4c4b7437d869e028404f871d11261db41f5840e865f1c745a6890485ff015c02c807700f201ec02a82ff1b06088405080a30e261c5c4b78953067a25ac38e88911126309459a876d1ac61c247288d970d56073c4b9832f06260d062c48597129e039c49b432f813e0e441e586ff128d0bfe32a865712de09fe4a587170f8d09d63a0873f030609d448b895714fd09d62e68a1e838b34e4169417b8c9e07320aac0071c31049e046856281ab00648f98adc819f0d543c640c985be01d205ac13d1589026e5a9807480cb199c1b38067009a036c2108074801b117c6a14007801a001c05d8a60801b2ca41cf80b501762d6c17582f9000a003452180651d92032417f914880cb02ec17c8b29180e0e7c39684f3016a09fc015832f16b60bac41e815d2291003605d800505f22ca4603839f0e5a13cc05a827f019e043c015832f0fd62d6c17587e518d61d843bd8cad00ca1e5c3e48805001a2f0c04d9148801b1ebc13f81e1001200340938788819f02ec0038a61131e168c5948c07073e1cb427980b504fe00ac1978b5b05d60d2c06785a910790326175832f016a00ac594839f0e5a301c2798065100a09fc2f28b5b0e220c0a05acb5b05d60e7c183802901760cbc3f58b29180e1cb4279815d0192186405a80d50ec21ae43d188050cf20d0206ac2eb0fd62ca430d40b596b60bac1cf830716521cb40ae8c07018e30f4003832f0fd6155405a815504ea37b41be817b02621e843ca80d482ab02d42aa815d09e6031c01487610f2e035606a834b1b9103265ad82eb073e0c1c594872d02ba00a461e80c90aaa02d40aa833101a90556594839f0e5a301c279832f0fd60bac3c987970f3a1d8413a8ded06fa0fd409840c996b60bac1cf830716521cb40ae8c0709e600a461e8007065e20140aa834b019224bc5278e7123a905561758b29180e24d43398b5b073e))) (q (ReplayFast.packedGroup 6 0x73c04f824b065e00e4020835703da072400e8f330e2e15ec2e2871b018619ac25d811f02c1030e38e888b16b2114427f84f70d263fbc3108ff6803b0d5c18781c903da008404f8071023a092c5c880390082030c38b801d071a1c6c2b5810f06fa11fc2c181190cd639b2061c56b021e041465d858308fe12541be409f823a0d5c0bb8117013e068c2f08ce5023e0c3a04fc117049604741ab809f024a038c186807505160a140f4842d07ae065c0a481b70bc1027e08b809f049604740bb8b9100820d5c08285e119ca145408c84b5062a0b8403a81b502da1d1423280c285c30d5c18a811d00de0a2c14286ed085a06de1c68ffe822f027c125811d02ee2e4401c8357022e1c5c2c18105061e0c348b580e30232073c142829303ea0a2c37684bb085a0e3422883d90e3a10147f1888b1fde2d643108d4c813f092c0bb832f007201041ab847f092a123424881b7035201d4187809f061906de38d856b06ae043c1eb874506fa06dc082801707f622aa0dbc12501c60d020dac1b703f105de125804106ae1c6c38b830d22d607d433541618e361d440b08742823b092c38d811d0e2e010a08ec357023a0b846fb824b04c2133c0da83d7063e005c0bb836706fd0fce7b4807486ff133c6fb8357061e419c2d8431f8bba0c7a0dac24b065e04741708df704c22e442b5803900820d5c0878021036a1d1438b847b096a0dfc1f984250a81133e08285df0b05109628b892487e71c744448a9711222b3444580b91cd10dfe0bb8b7b1da90986125856b007201041ab810f0e3611fc24a848d00860f5c3a2837d15820982170c11d065e1c6c125856b007201041ab810f00e61d441b382e1076a0dfc23f8495091a0df41eb80430e890f5e06c829d02490dfe03890bd0b050df600680370e3a222c4448a9706fa0bc45458cc507e202e43fa850f001232321bec9d913ae2a544cb40b9801a00dc3f582f1151633141f88d0f1d0a1fd42878c8d010a02e405b87c9100a31941bf82731b650d0603a81e90619045e2c18117061d09861da848d0922005c1fd897f070e0984077411d84961c6c1b38ed506821c5c2c18043023a12f21a0c35704960cbc38d834106ce06a45c88495008640041878df708de3db42d7436784962dec2e2832f0e361d441ab83670e2e2ae21a0c71b17220d5c08f81170e2e010c1a0867b091a03643a2900086cf0ed468f43418e2e010c2c18ed5091a327c06c87451d6d0cbe1a083570f7a0f2c1ab871b01c60d9c1868f570e720cbc2d7829317610d9e392832f1abd0d061a08357065e1a5c12583cb00721ef418680e316621c5c0e78fef0e3a222c5ac8f2886830f2c39c42af81b20c3a141c2af05050cbe1e58d8b1825092e1258a6d01ce109472d424b84962e4450f8589141d092e0d7824b194a2e442f2803906820cbc7b38016865f37dc0b78ac10e3a22244458557001a00dc54b87eb06ae0bc46878e8507e2309c1978a8a8683092c01c81af194a2e442f2800d006e0d5c6fb817705321c744448a9711161fac2ab82f11a1e309c1f88a8b0fea0cbe0798b45101204943be8085117a038c3d187c90f1e01d40e1826d1b66054e1bc837f02a636fa17fc3e10e7a340c216424b97221c6c1258d5f11824162125c3570baa175c00b81af0b8a2e4401c871b0e3a222c5948cc50e7e1b4c12583911bee0ed43958ef3047e31fc3bf424b8aae05de1fd8135870e0abc216409f83d2036201cc33d0071013e0d78357061a07d4652916a807301041ab8b91133a16242cd899f134606bc01d89af135600e438b85d3134e17ec251853d199e269201ec1af06ae17f417f8c790bb214f400b8df71d8d00ee0d7804106ae1d3453b40398082268201bc037007224bc027833311fd00de01d803d1a2e027c4488b35006e23ec71088ff009f00f4197824a806f00ec0278907007224bc09a88ff008200dc47b409f8072027a09ac039125e05dc38e403b921600e4497803b0269013e02788f7065f00e44978037806e248c2cb87171225013e01e804f172223fa027c039009e24ba09ac593122500f64878039125e3b1401dc0370e2e248a01cc0370e26248a01bc03712261c54497803b007224ac01e813510ba0ccc19c833d067e1f9c47f890711f623dc78580411206242c23a859f121d0bfe2ed81a484972e4447b403d807600f41eb417791122a5c4424135807600f436e8df10e39027e38e892e809f0d1444287e711263cea01bc917006e24bc027858f1235013e01b892f009e00dc497809f126615ac01d803d12561b743218ec510ae2b344878b591122345c2af8177123e11444838eef181e308c34b88ff1702240a04fc92b006e24bc2b584a31d8a247c4878d17009f164c48540378c72013c04f892b006e23dc00889330946247c68b813480231d240084037806e12748738906826b1654485409f9236171c31c804f0b1a242c04f80e11256345c49984a3123d027e5c98906806f24ac09a891f006e23fc04f892f0496246c25189331562223c48b424b826a00dc47f809f125e18e42c888f71a76245a09ac09f125e19844858587121e1b8448b4037813e24bc31c803b007a247c5b6885d0f7e24ac01b8667026a246c25189330e92004448b41358b1a242a01bc91f006e35ac47d409f8c721c6c0218916813b0bcc7b1407b8276031203cc1351825) (q (ReplayFast.packedGroup 6 0x1c4c04e8a250c5628a204ec713008e0044519809d0c56040204ecd1700221972023c0110e262a6c04e832b0e420d641b1836508f628cc38a8d17008e1b7451489630835011e38a80111a2e26841058a3b0cba27ec4c190951372011c174874107c202ac0e788f504562f8423e87ba81571c4c319862f08e602ac78986ce88f72a6c22ac01115a5027654d8011013a2b4a227c713002228ca04ec09d0442345c02982b11a2e004438a86f6884b0b147a9842e847311cc7a9409d802226843a7872300222a6c3898663047100de01b809c801b003429643f3801a1ae21edc037001a2aca1ebc00d1c450e5e01b800d10110e56006803708a90dfe00680370e3d0df600680370d5d08c601b800d04610d9e006839686bb003424d4341801a2272140c00d05010cbe01b800d0de1011601b800d008900fe0068037007d0cb601b800d153d006e01b800d00350c9e0068ac280db0034036400b806e0034005431f801a411218ac03707290c2e0068db085ff00dc41842e3801a3242170c00d1d010b2e01b800d059506c6006803703610b5e0068ea6858300dc16b42af806e00348e34291801a00dc3b1428b806e00348c64285801a00dc8d14261801a00dc437424b801a00dc472423d806e39c2111c037001a1ba210cc037001a34fa0dfc00d037d08260068f30838f003456541b7806e35e20dac0371001069e0068970832f00346024177801a37520b0c0371b3d052601b8d9c823f00dc0068de8823b003401b8d0a8233003441e40f1806e3382070c037001a323206ac0370eb9003e01b800e816b00dc0068a7e813f00dc0068786810b003401b878280d700dc006876480cb00dc006877c80c700dc006808480b700343b0404f801a32b2021c00d00c500d6006877a806300345544019801a1dda008c7150e2600c400c85630abe00d47d1908502860044047829505260a241c380430dc2370c0d380c11f5a0732021c55f00d60af477a80ef216e3f3c2e283fb1135004638a8713006200642af80351f46158c8ad81a70022058c6e18f7f18ee0302008c03518821c5438980310032157c22880111cfe01ac81e834d05c633640278ab51556128c77d8043140d00d638a8713006200642b180c70abe004402d80b5006a2aac17480651812027c6b2828d0c760d34196823d0726380a032c05b00321c4c38a90b30062157c00884ff0da20a5403286fb0d0e0b048d4911080cb0064389801100b61c54018855f09fe1b441478295016a00d42b181c7123a01946fe85b1158a22ca01ac7150e2600c42af8af106ba00d427f83271cad00d61ae87150e2600c457890b30ac600448ad80351812213404684d103ca3f64732894507b502d602d80190e261c5485980310abe158c00880b515e22e4406a803518120234268807503d225146b740d58e2a1c4c27f8075052a0a4c186832b06b223e205ac05b00321c4c38a90b30062157c2b18011155601f41468f05002e09946e2809f09fe01d414a80d5235230a41608910813f1c4c38a90b300623c1400b82650ac6004401a8c09205a394c64b868f09a218045d789450181016e00c87130e2a42cc018855f0ac6225c37084731d5e3cd445f88f5175e1a3c37d8e5311e60a32027c4930411006604f87150e2600c400c8b53009e345c070805b016a030a070ce7f19fa2df41a6409f81c21c4c38a80310032345c0278e7f19fa171c08e8ab880f7269c4d284a31355010e38a8713006212cc039855f0ac63e8c23190850182398412d81e90085013e3898715111e00c400c8d170615006638a87130062046400c888f00f6027c34b829505120a4c77f80f1061a0c4c39083591eea11ac02740f1988203c41c68a8b051903c638a9021025a047c078828c823f0e1c1f087132181027e03d81191e6a07ac00c87150e2600c42af8fa308d603042b1407b8032046438a87130062157c7d184732375006608c87150e2600c400c8f35023e00d43fc843f09a201d404f80e903da01ec09d81fd0b61027e38a87130062046400c811f0ff210fc26880351e6a027c03a81f716ee088c09e8f070839047e08c80191e6a07c40fa828503d60a445508ca316ed046608c871319fa1c5473f858d1c95047638a87130062047403984d10b6a088c604843f1986147c27f8aeb0ace2a0c060411d8e2a1c4c8de83fb07fa005c49284d722b1046638a87130062223c2af8d65181216d408bc6c3011d02d61e280b48187326c03a409f961e07c40f381fd0b5a01d406f80c4809f02348428043831e410c1c3403d876a32ea01dc1911d9500e617889de803b092c38b8357049600740d78b910e3600e42e98043194a37dc027826119960c3c08c84bb07b2445a01cc01d049600f41da81af007214f404f85fa8073007401d824b06ae00f41da81af007201047a3871d1122309404f866d0a4e030c08b87411a8a28dc5aa88e8822f0bfc39e89551499030e1da83570e860f841f98d51070d027e2e285db0bb244e43a1801704ca1d6a01ec24b003a00ec2b580390082043c0618df7013e1c744448a97007a013c440837d2316343a01ec5f10079027e00e81af013d030e00e81af0a7a027e45985fa803b2e4401c832f023a00741c8893917fe28ea00ec357061a027c039832f049601041ab871b003a07e423782af091a113c27a84b7061e047c3a88218803b) (ReplayFast.packedGroup 6 0x1d22eec4731ea631d22bbc8d3141e16fc018417391261db44448a9707d205cc206441197161c02163c2c700690c76008859f14710ab644483eb168a2e4c4488acd0dde0ab48628205013e1c3417a879b063a15dc07f42ad869e082c38e8a9919c505d62f1834f05a21c74449876d0c02224461285f1166a009c6f182ad1bb234745f480310e4e1e9c2088175033e185c41481b50a0e0aa42ee85348c2f0d3c168871d11261db430082ad0e7d18061d590a6855b0d3c38e8891184a17c41688b35004e0fa415645f18d622572013c027005608ba156c2ad069e1c744458b290dc6021400c86b32349178e6f18a0f069e1c744488c2511261db4168840b0e4e2fa461c850911162ca4469859f1b0917860188ad08bbf1bf4284872b010a0ea400c45dd86a6357205dc88b017626ea07bc98513a60cfc8a783f105e203dc1cb45db8bce2e4a2ecc01114ad0afe03187d0857b003c41040af815e0c8a14ec01f053908764da89c28437086c10e82bd057e2eea2d0c1310f3e02d209fc13f0711122611e8620890b14d4021882c889b215c43a8b6f1926051406a8488884f2dcc21844018f8602d21e8c33913e509261ab8bde8397072c46083cb1cb63c845d441cb91823c845d4814b2039059e7be8ae08297072c25a88c11e423f740b3814b13a5072e25a88c11e421ce42b18fdd0722031c0e58dad15dd072e1b08c2f1e421ce42af8563084e2b84233847309ee036c34984850396091438b866882cf059c0b18c1316a62b820b3c8c11b59058e07283de8297019c8888c1309a22b82084c3d10e361ce40848b9d01ca304c38e888b16b20dd47e08593140a280456b8a068213157c01187350e9a118c0a58a8f01ca037c0b181671bca0ffc0848cc921b2171436985fb0b62066429d8f591ced052e23184ff08a21a5c1e88c6307421b345c880db05260a240a5871d11162d6412481cc8297036c392871b082610040a54249849218747da8215188d0e861d08db515ae289c2cb898c87a3031c38d844d072205ac68b855f1efe2e741e883c30b4234ac59789411ba626e2226c71b1a2e157c5ce85a10c4a1ce2011c71b14d229d4011858f089a345c51e444d8e36176c48a81e3089a29a46a9843e889b078c2ed871b14d224541a4896d03b61c341ba8620887f0d242ec43df86c225220f1c71b14d2157c38d891914d2078c53a846d1939078e011858f134628bc039871b123229d40268a6916820f7c0f18ce5195d078e53a871b14d224640398b4107be17747fa8d170bb62454011858f087e136467e871b1682163c026856311ae031c06d81e3042a091c16f801b13d50f7e68b83df087e1374622844d1b250f7e026851319ca0f7c2d745dd94ea1c6c5348d17123201342ee8b410abe177c1ef843f19ca16ba2efc06f00e62a3c87445dd9a1a008a2edc71b221e29a2011c71b123229a453a8f8905d20ccc68b80231446354c2ed4185809e1f42011c55f0ac6031c2ee8a25030a0134231846d00ce01d42b180db042a008a2eec2e90666345c511845114521c746e9888b07222d6477786970d561ce451641858e3606122edc99f0bb3076c58d41859682287a094c185031a04a20fec51f090d062e67281fd0bc6062c09445b38b3628ba019c6ab05a200ca2d3c5bb0b7a04022cac6e3016915ee38b8a1e8a831a6447e437f86fe0062296cae11e85147e40b809e8a2b207400c44cf8d3227b225dc35b1f3112d60338a8e89672324513449da1b6229224dc5c50b5e28e224ac8070169124e073835b03e60c42091c29d02451236074910900e911ee0428616800711f430686dd08f62f9c00188630fae2fac43a8e9a88fb1b747d3873e88f71b7423d8be7000621843eb88a110ea1ca46f08700800703745aa818300d6209405a86dd14de20bc001889f17d61da45e983170e39000e395872902be09cc27280310006130a23dc0dd0dba209c39f8085030633d206ec60d0dba232469c82a501ba443222ac6dd11223094227cd390e0508ae620822a83af075c1d688cc8837079406743a19312165c511436582be04621b1ca5d0666270a1acc6a300d90ac649a87288457318452e41f786e60f041e182b1045607dc58e8f4b0e5e3d3c338862d194211a4077422b93be0f044e382b103ce26b44ef872504563cd4755835916610ac67a5872f1e6908ae4ef81cf056208ac53042b185f2277c110873911ea3d2c36286c70e5e0ac40fb43599abe21e2158c1eb19120e32115c2e905f2088404e8391077627d47a283a082071aa4353801881bb21fc43a409d99da316c4d6409183da36e2023cd53003500460088715143e00440238a2f012200440238a2f0e2a364404e801114761c4c5198d170205027638a8011008e33ac3898ebb01ba02747908c4081bb1d2c1f888c30519027638a8011008e33ac3a3404780221c5438980470b020d6406e88c1175631047f7822b0c7602743c58acd0b4e28ca04ec04706b208ac31d86270022027206ec71500220d8c06e822100a60ac437b40dd86c6088402380dc86c7113c1ac87150022287c51d89a10c7627f40818663093a18f2158c2b106b3113c00889e921ce28da115c0470e2a004450f801113fa161c5074101810a006204ec2e91375011e023809d08a902ae3208074813b011c2b1874918ba1cc439a893d1545011e02380110e2a)))) (q (q (ReplayFast.packedGroup 6 0x2b5c6e98be508a206c42ce429b804a230451d4139802228e419583610c65009607b89bb053610bc44580bb16522d6c4e981391162009209cc409029a0ebc396872b1d92057434b86ab141e0c2451881cf0c6a38ec67f40258536083432780f7137610bc4458891111202ec5948c25152e274c5dd84db0d2e1a34347826509ca0094396839107120166132825f00b2005c26584d50271009646986b10032210401880111472179408c8025010639cc4414025816a140c3718017004a09d2272c011157a28e226dcb2916b2004451c80f71376101c394844b0dc61b9426d85bf09d6283c55e80630fa236f40088a390c6228c468b89fd0b5609644c244db802228e407b89bb11a60064227cabd0109112e0088a390812234c39f87411526113c225429b802228e420480f71376234c51a869b085e3134445889116521f5c61288b1173e30744648be7075e0a6c1528a93089700c40da8e3e853719fc340861309ca142c28a84c2841b149c14d8a3b085e2244612857b01ee26ec14d8a3b085e02ec4e9820d11162ca4327844b0e560e4426d919d09fa2e8226dc527002228e407b89bb053628ec217864f0176274c106844b081238fc37286e311162ca439583af07221ca44588889152e01bc26d85110d1a004451c8abd016a0e24047857689b732c45a18016841b004451c842f0812149c2038a3309461b745188e3f0d2e1a6c51a868d0a2213d426d8dc3041a283a2bdca35189a3152225c6970d561a34518851109ea112c7c8853e885f1024153429b81ee26ec0088a390666193c2178985053615ec57085a309f616762af8a0e8af7004451c874d0a4e15ec21981ad00ea1cec36186c7146a31340518a308537149c0088a3901ee26ec199874d0b3a2bdc14d459d885e26143128ae0885f149c217874d0c9e06bc1b080c9086213f427a83bb13a61a3469e8a34885f03dc4dd801114720ccc3a6864f0b3a0eec5d5829b20d903263a68ae110e210bc0d680c88c4b004451c853d0c49193e0088a3901ee26ec199801114720f8407b89bb0bca28dc1538889152e1d043a186e505d21fd48ae8571072d18ee038873b151e232451a457b89fa1cea18ec3fb19290a6e51882c5002228e451b871d1122309438486970d561cec51d41718b56261207bca37053605c451980f7063a0f844e985e508ea261431d8c5f0af518ee0088a391d86165c1cb40f7802228e431d84090e3a222454b888b16521794469837307e20bc468780f7168a1fd40798357035e2e6c1858a0e863b004451c863b081205c4519871d1d86222c59482f9080e17944e9864f1d32097c38b8a1f0a32317c04287f110721954600872b02be0ec4030831d0b85195631d8a1f0a323b0c62f808511a61aac35986b1146200640a6831d1efe283a327c0111472102438e8891184a222c59488d3146a313434d8b9f183a443471f815f04f213ac16b463d9d720a420b8c63b094628c4699817113a518ee2748a3a8c672d3c07bc9d3152e004451c80f705e23a12313c07301562fcc2af46258b5627f22d0c53d18f1102620485a1141e004451c833f037516ce54881268b43102418e85a086173584042830a8b43189c4f445098c0a081c1be4409802228e419989ba816302c451743e98c3e0cbe17e872a85e716cc51c42a780221f6a142c0fb032d06ee5c8898482eb128c052c01114721aac79d8891184a06ec0528d75067229f42758174814b004451c8f3b11122a5c4458b59067202941798e7a83771b8c142417591a6004451c8f3b11162ca43558a8713761cac1d48391067229f40af8891184a222454b81bb1d162d6401887b502ea2bd41538211064210241f487030bbe1c22153c01114723cec4488c250d562fa461c8509050905d620381748377004451c8f3b11162ca45ac8339080e1aac469870d05d229f4395861f160226ec0af83910752073c0dd831f197e36da142c01114723cec4448a971122309444587d716522d6446981bf0672101c35582a707560ea42d0875909be2e4c3948617065e1c3430f8b01050a06ea197c33906421fd4197817982f2027a30bc0a505e60c822d0c6ab183a3a7466386070db613bc00c87c1103a256434181b904a505d618f81cf04420dac0ba42f5814a08420ddc01114721c744458b5904fa1aac469870d03760bd453e861d065a14a65808364854f222c59486ab0e5505c60b8898508ea0a6e18e8a0e82e3004451c85ab0b4618944fe41318b52261202dc3e300b502c60088d291471016e1c9801114720d1430b88930eda1034175888b16b60c0c0ab8a371746102c3fb8bb90fd6234c1bc908b037205c4058829b15fa04c43d087a30f5e016c03281e10a521b64051415187260bac3ff87fd0fb21fac181837921160a9c0be80b102a2168230bc011181e28e2182c00716950b1e0088616841b004451c8889152e0ba47428abd13d228cc4458b291d9222445668b3511a6167c2d1820d1342075c1058269010a1dc43e5801900963ad4706420d9112004451c8a9705d2166c2d18985145e06bc2cf89fd1466222c5948ec916b6234c1108361190a216c0798a37018e029c75a8bf111620c1410682c68c4f004419c8a38863b004451c831d13fa00742d189848c4b345c5074621975628ea30bc0231471178e0f386591e05061e0ca818681bf157c2b1846d01be) (q (ReplayFast.packedGroup 6 0x72413541b18802094a0cdc0fb0291065e72680248313148c28b85fa81df03bc01241759cc2315a09cc4a50af1047601280110b8a07dc39c8edb0b6102e614689de816707042b140a99ca6063a036c19705de0472012c0a9002228e40128a2f0b5201b44f480b3137602e44468139055a268209cc01114720094517806d13d222343778c19010a1f2c449876d11162d6c05989bb068a088426f862b05d22e4c3fb82d5171902e60088139147102ce0088a39004a02e451740af816602ba05cc59b0b5206ec5074009968a0bc405c800901c1055e2f38cf28263039c83e40bb85de003a036c06d015302a451940b191ba054a036c011147200945178d3702ae28ec0368011147202c40128a2f0176052c09841738c7e190c307848680db004451c80b11376055c0ba8a370c7228d430686dd06e6101c0128a2f11a60ba41998b390e3a05cc39f8b551116224451885cb0b920fdc5ad8c25159a345c0318c9313fa0d1c3d8869d0d3e078403641758686274a0b9c6050daa03da0b8c51f0885055e01280b1137628bc469842f111622445948acd18d630640ab8a31102a2a9c1be415782ae283c0128a2f002228e42d28d1882af004401282f2829f14c46e84111876a0c4c187835503f102c60128a2f002228e4058801d026102c601280b08177009416340a9804a004451c805b8e2e008a012c025146e191c38b805a80f30fbc148405b802228e4540802513d2004451c88d306720fac51b80a914621c740ba888b1112224c51d87eb152e1db44648a3500b626ec03c8a8f18262e048d8839113a61384206840b18ca0bc45a287f5029e0b2a03cc05b13762bc4507405b804a27a40088a3907d628dc19c80a914621c7444488c9146a283c0ba8a3b152e222c5ad8b5900f206c42f288d300b60e945df89d301e602ec60980df1026439c2b185831466125c7bd40df80e203942b481fb08ed02ee4448a97177e0ba4449876d11162d6c1c88f4f081a0c0c0b984e10222055c2f040a9802228e451b802513d20fac19c8a0f11a602a44dd805b05d21c744e9888b0ed22d6c01f88c9147628d435d887b07223d3c1808473159102a603c89fd002228e45078b9102e101e603c8a33146e009431540a58152037a03cca0f1a2e28c431c802513d201e432f8a371342029405d8a3a80f3283c03c8a37033600944f48d17146218e40528a3b07c206c41ff88c9146a1ce445c8f4f08060624652419b802228e401289e91a2e28c419c8a370e3a222454b8639014a28ec1f08717143e232451a8a8f15e212d44dd8865130901e601289e9141e345c5188079134202ec51d8175146d02ee0088a39004a27a419c8a370e3a22444498c250eda00944f482d1002228e419c81b109be348c207839103361ce42fd86971df901e60088a39004a27a419c8d1714621c5c31c8a37014a1c7451d8889152e137c03c80f31f5625445df89d3167e26ea03cc02513d2345c5188a370c72029451d871709be232451a807908be02ea03cc011147200944f4820d146e137c68b8a3106721c744648a350c72029451d88930eda222c3f5853d0a7606c438b85f70462102c162807918920b0c10b86f5024e00541b64079833204b463289d31e9e01e2118c391002228e401289e9067204242b1420d802228e401289e9067206c41068a3b0bf628dc0cd871d1126137c3b688c9081a28d41c891c11825083601284df0e8600440128a3913d21c5c50f88d30b2e15c44c28b91137617d41ed41b1804a06c2093c0a9024d07060fd80da8363171426f87428177004451c802513d2274c02d89bb05e20ce450f81750e3a28ec4458889152e2b6c4c28daf172228d42c08d0480270e9c11882e9002500960129169017504e638e8011066628e208ec54b100903de38e888b16b237ac4488acd184a1f5c58c869915ae19f4381814503820bec4ac40bb946e00943698011147203dc4dd88d3036228ec204811d0d661ac405d820d006204e43a0420d875e2ffa09cc025036228ec51b811d0d661ac405d820d027228ca106c409146e004451c80250da603dc4dd840711a62d5438e873f17fe060c44883af184a2b3401880190f9a0fdc0da80850e0e09a410581c482731b4c1fb871704e902ee09c81b11476047407b8a370d5628c434d8a3501761ac435985e511a608342a781191b86053414d80731efd0a6e8cd851c841b283c0088a39036228ec08e8727081203dc4dd82e90ab6374a05dc409146e004451c89d301761c720d8cbcf0273004451c80f713761a5c08e8a3b0e9a04e4153834b1a42261209cc697023a28ec51b80250da603dc4dd84071116224409c8b59184a06b45478b31146a28c458c8be71192306c3818eb903060a7c15f81c482731a5c08e8a3b0e9a28dc01286d311223094208411d946e009436980f7137610240088a3918021c74445889116523094458872b075e112a064c2e91d0900960128a36814744dc448405980b21a32012c02514761204051802514761d3410680f71376004451c834b18f22612051c29b146a009451d8011147203dc4dd80a313421c744458bab16b22c6451840a38146179409c40a381ee26ec4e982eb053628d40128a3b0e9a193c0088a3911a603242708c4d099628c40d880a30e7e0e441cd839d0a0e047431d44cb804a18820d8ca35002228e451886070d32) (ReplayFast.packedGroup 6 0x94c248c04d0922216c25e8ce5191e14442ad47198cca013433085e505e61dc4367871909fa13fc3bc477198da06a43bb8743198a0f8405c83b908611dae29c85e50a3a0cac3b58c6d0d760bcc3b847778b8a1d723b8c423032e00947ff87848ed714e439182fb06c608ac08e82ef01ba176425085e50eb71c5c200411d85f604743a0472d8bca100208ec3f1017204745f347238a721cb43ad8df50e4614e23adcbc5066637d429c809d0a3a2cc463689c906c6000c4e086590b4a18840268661021a3bb403a45398a3a14e46fa8333178a26f45d589c90eb6019c63683631a2e000c31089c10ecb1c5c85c475b8a3a027429c8333137a37d40d785e10eb61d8602686650a7633942fd475b8b3e188229cc09d0a3a0cac161836d06620ab40d7876118da08ac268875b00ea14e42fd475b80e60b7c3ad87408ec722c400c476186da1474038806f17561a44367475d884615a23adc3e107e210b47a980b88eaf01d43a9c13d0b011a4621182d8831317ec29f851103121a423a8c3b707723dfa3a7c565060d1d2e2e585c90e7a1c1c13d8d390e930afc0e2474785c215a23a2c6210e77164c38b86468e5b169431043cf8da63cba068c3cf01a11c9e68b84b6853b259414e4723813a14740b184b78b3617821ecc12b191e00941ec8ed3096d1c86211868c8e3f3a0c0ca869b9f561602301c74d0c0515ee52a869b14b10d2617c83490af51c6e1a187348e330cdc17d851717cd1c5607785808e2717142b447118b0e0b2a37fc4d70dfb134400b46fb802e1bde0a183888de3161c16a468586620ab22eac12d0b010f8e05c834507c607e619b88c905f5022e0458167866e0bec22588c88117022c34b85b1179e0bba081c30f062607cc1b8408b82ce1a6404540ff8ac21602045c08b00221aa2045c6970de2022c2ea828d03f2059c07f8337058e17643788b1f058600441b682ef0c1a0d1c67a8c19154e0fdc0358085016a20940818ec9075e034c44f88a10fb235dc3c88861060e05840dc86848de30044377ca8b017103fe00880ff0d53112c3a040ff8d5202e41b783370bb218340088167058e07e41b6820b0d3e0f841fc83f7164231f45e985470a8a150c2e4885710ba02d404f800d16b61f5c3f388070f361a1412781b91d320b0c04e80a717de03fa354c0111515059e0b386a88ddb17142c046e9849e3a620d8c2a503611b86235862c8dab176417d833720e20dba0b3c6d50baa0a3434b81670e711b6e32c88548dab16c436a82ee8db30d0c7a546d58d2e0d0c39846cb8e2e1762363c0ef01891abe07681ba83f31abc16385d5051a00e417482c303f21aa2357c54f04a61c5c2ec86af066e112c67a46b98b0a0db2357c0390d2e0ba416183b50e721aa62d882ee8d4f47a475f46a3894a345c1d2438d898215a20ddc38d12fe06ea2eac6190ba91a7e2ec8cf5066d1a6638b82528d071c5c165467b8b320b5233cc5630cdf19c4337855e8ce315a488380248cdf351c62290650b0119ae7d48a54899f27cc26789f08baf28a4513869b1459175619b82fb0d320a322e9ca270d32288a2dac4f1143116c619b869b05f50cd619c833506dd13b638184ed0e0d0b662688568838b071416c400185da00022d6c0731a59016654e805880071a6c00145a780de3ee2012c5b5004916062d88024827704ec01244d389a6009226cc5ad004904de09b8024827b04f4012414382860092266c4cd0049135e2eb802489a3175401244c98ba60092211c4d70049108626480248683136401242e189a2009206ec69b0daa14cc38088750fae037439f85cb18321604417842104e6169c08a4027804e0b82000c0010681032619980c880af108c02b439590d60e5213ac27501710a1607e828488e301c4238466995be0bba333c8c505190436332810c865b00b4196431f80560c7a331ced90595084e04982128cc3199470842db87f60b6a32ecd4905dd0f461e882fa8cab1afc55b464f908a0bea323cee9059518ee70e83448c671eac05c462b91a20b0a312cbb7066d18868bd82d48bef2e641a345f5a1aa0a322f0d179058d16de8c080b88b5f415419b459d92620a322c0c5a5068d15ee676836e8aef11946d145698b5e00922b0cb7b0049156e2db80248a471994555451f8b1226da008c0111b990d8e00883628a3b0044538409d8022027228bc0111fd5126e008849a8a2b00444844039802200e2006c0110019141e0088cd489cb004455d44df8022158226dc0111ee113560088b9c89970044643423b802208ea25cc011161512960088b32892f004479f445b8022116a243c0111fd111de0088c1e889700447a2442f80222ef2213c011208d107e0088f92882300446404409802240ba1b5c01106d5100e008909e8803004480e43ff80223f721d2c01117510e76008891886e300441b8439b80221d4a1b7c01113590db60088a44868f00444754345802227d21a1c0110ead0cde0088a5c860300441b742fb80222982179c0110ea10bbe0088a6485ab004450442cb802228aa163c01114350b0e00889c6855b00444c842a780221c6214fc0110cdd0a6e0088668851b0044527427593b2314c4eb426ba3520092129c01114d108c60088f5f066e27d2106c53d0971016602c868e83f7004420f41f9878230320fbc2f11caa25420e4c427086907065428bd68377))) (q (ReplayFast.packedGroup 6 0x9f418f407781ae02e202ecdf50d0a0b0a00ac1250bea1a5c04e851d00ee0b0c17d801505aa01741b1822b09ca0b1476180fd06d9017628e801500ba049403b80d5092e052c0de40d5824a01dc2fa80d50c0a07042ec430796b22ca4197862283831c5c02e4139899217ea06ac05d024a005403b82d505f617d434b809d0442147430e8abf16b2228443a8ec302720db406a81bd8e2e109a09cc2fb05860d1c20385330b321c24163814b05de20548f08c6b05c503f669e8bd7038221dc43a81d503ba213c3eb861d0cfe30844118be681ab06bc16286c30379032e07e80fb0019017603b82cb05f63b0c28c8c5f0a3a01dc203809d044204942fa82c3002a0b2c06582e905f60d1c0878697010a02d43c987cb02720c6419485430a92152c06a81d50c3e214c5ac87dd10ea1c240e2827900ba47d418343298f162afc612861f0e1207740e2431989ca2a3c36181a9037a100209cc51d00ee005416a82fb013a14cc198836c81970b5417482fb068e1a5c17784a306322a5c41a8c5f0a323b0c042809f016a1f2c3db80cb05fa07540ee872b0422071444f88a118e6309438481390f2215242a5800c82731c2c0a480fb06521cf409c40cb85f6146404287cb016a0bbc16a83470d2e032c6e78623075a0ebc5ac81c5006221d429787088197021441c82ef05aa1a5c228849708b6116422980cb00ba0dd42c685c2819702141a38019075e1cac44f884f0fb2187c183860b068e021400680cb00310dd634b82ef0e52227c3ec83ad0e9d0c66425889910e62054394872b05fa0ebc311896908b20d940188bdd17aa1f3437282d2862f1e0406a4015813a01dc092851d0656005416288c105ba109a162c1af062e1b2200ac07705f60b0c09285f50d2e027428e832b002a0d8c1158c6309ca021c15ec04d0d2e068c1638b530abe01d422882df0526331c12682431096197c1008af916d617620d1c4a1068e150c2a3854505961c5c2ec847d089a2d643eb8eef0c3e30840ea82bd12b1021e17488050f1e1e2c6eb8875109621843818be71516187c60d867f184234e40ea8822802b147404e81250bea01dc00a832b151e021c0b181a9009a035c1298bad07b234442be8580802b0db4213865f0e2e0b2c28b8014817b04b405e401585f60bbc25184a105860d1c34b801503462d6459488150e563b7c8f08c6b00860bf44088c6883471c2c41b8519154e2d9c743809f0632205c2228578802b1b24177804d05860bec34b832b034621d439f8b2516ce1b4c05c83e11776005412682c505be1c24368852709fe12fa0d1cb5916520fa203bc1250a3a02741958333034601dc555871700460b7638b804d035e3214741883f032a197c2fe85fb00ae14f43e986d080ef0494199809d178a147416e836300ee26f40d783178e9a14e436684fd0c0501de19981250bea17944648be7062e01dc38b89c116d6166c42b85e116b20dd45e042dd83460274199851d151e058c2f088c11b49035e09e8de502da035c1a0802483470ccc31082dd0346027428e8331835e1d3429c81bd8e9a180c23884fd00e9068e19981250c421cec5554199809a216c5d685e3017e123c2bb4125834617840928d170c410496250809d03320ccc0de8363034617846fa84bd0a3a0cac5e2812505bb16944de4125835e0494362853f0c0504960d789c91eb6000c4e086591efe0b7c14a8d691eea10b410a846b129a064c06d8124837b068c2f081991bea019c63641a383320ccc04e8df5097a1474195854f034631b40d4859f0c4219940828f10834702740de86210cca068a0dec59f0331068e0cc8333013a153c6fa84bd0a3a0cac0d18647020a06bc39389bc8347066428e809d1bea198402683330b0a26f41af8bab0d9d04ae38b8f10820b01345d681050256005c14e816b0ca106661618331055a0ba425e809d0a3a0cac17d876b05de06641b682f307ba068c0d4801718da0b741b18aa717ce06f42e28e9309f215a21eec76b03320bcc1b682ef05f60b0c17484bd013a14741958aa707ba0b7400b81bd086212641f880b907723d4c63684f906c61c4c5f3449991921d0c19b85c50eee31b21eec437086a0a541f0831d0e860f742e2821782ca16020ccc2fb05860cc415684bd013a147419581af0332005c16e8499085a0f8410b4499865614741618331055a12f40cc8017013a0bec24c80b907e2085a24cc51d05860cc415681af05f60ee47a98c6d09fa0d8c6388be6842f1d0c3a085c50da61b742ec86590e2e3ef410b804d0ca612642b4419985860cc4156851d035e1dac17782fb05d212f434b809d044205bc3b8877907221cac44f87e30efa1af46368f5302ca02e41f886890e8635846998b450b8a027c0cc87b701e62374194477d8ed61de414a82c306620ab428e81af05f60d8c3678be709fa31c23bcc51d097a0b0c17d876b05de1dc43bc8c6d06c634f43bd47798a3a0b0c25e82fb0ed60bbc3b887788ef71bdc05c47798ef20fc465880b88ef31d0c2e28777826e16023b8c16f05d206f634b83e1063a02e41cf8c071f2e1a2444f88c9168a35843ec833700ca02d463687a30f8605340de8d01060d1dae35d836304560472082c10517591c8e0268665097d1c6627e853e8a730b7c14a91d0897b027428e832b0a72179439182c306620ab43b582d50cca345c38c8b310352) (q (ReplayFast.packedGroup 6 0x345c2f08be70cca198402680770a2e06bc1af818710b63a0c03a85d9107e05ac699877a80ef128416182e9068e1c5c2ec810500ee0db2082c60d1d2e16e42e585c9113e1d0473181c717d60fdc0b8864480ef06bc2488104802b01dc2e2806700e200ec02e809d0a3a005421387170a2e1a6c642401580ee01c401d8067002a017404e851d065604a438b81870a2d04a63328b750cc20bec026832b0bb21b7454580b90e820f8418f82f30a2e04a40d4810d00ea144c0c5c2e1222504a621883b905a501de03382fb037a019c038805d013a00ec026851d065604a40d78c851d06064c0ca81a50bf614f40c584270cbe015c3e98075198a01da0c5c03b00ba019c17d8015013a147419581870bb234cc1ec412980ce01c402e809d0076013400a851d0656094c68b84270cbe3ef40c581250b0204a400b42fd83460bea038c51d002a01c480240ff97ce0d8a038c51d01fe01c4033809d00ba005401d824506560c1c17e8516860f019c28e805d0076005412283ff0a0d0bf65a982d308521ce2169c04d1dd62eb2122c74d1e8631e429e8ae08077019c024803b06da147400a8bce832304941708f27004a15a40c889da8077012403382fb002a017428e85e5048a0b1c1ff873915c20a7419b814b05c21a34012803b0ad10a7669e80b8848b019c33d417788460c7207fc0150e61012603382fb0586005402e809d0a3a0124369822b0dba176407f85f505de0bec355868f049e0ae405c83f10d1103fe32c868d0c5a428c2b186db0aa90126122805d0a3a03fc0d7806705de0b5417d82c305a601241d686b30539012602e851d035e019c17782c3002a02741958ec30e7e1d0454585c5017236841f082fd0bca0d1c0878221080e05dc02442fd835e13842df8f53058e1f4c30d4177875e0cbc3ef404985c605dc01887070ee621dc024881b0956156408c42d3848a017428e80ff035e179403382ef05aa0bec16183470bea1aac64c87df0e020bf41d6887710ea213c183896908b20d92137cec30e7e06d43a0424581fe019c16a824500ce0bec295806705de2a2c05c805d0a3a005404e8221080e0cac18f8363011630745f38741114217141fb83f9184a218403187d1221a0b4c137838d0d01091603382ef00ba147407f82fb002a0274195833083cf079c10a824487b30c7c05c437583ce0cce10a867486632a2c05c8115065f0c7c045432985be0edc12f8c50863f06bc348831d03e20edc3e941f1835e06641708f5301ae01d20ccc2bb002e135c2b4407f8f9a210c169807f0106174207fc06705f600541b68199059603fc2e585c903e23b0c05a4319a316190a0f8c51d002a019c16182ef06da066416580ff03e20bec16a8533068e0c642de85bb00620eb435987de8633147400a806705860bbc1b6809d080e066416580ff03e20bec16a8533068e088408a86b10d6600c46358741114230943a542b991722a74346842306820b8418e80171ea604fa0f8c5cb0b8a0bec369822b0e7a078c346868f08460b8412781f10bfe02e402c831d1c1107c61a385bd0b761604018812d00b21acc7cb80b881ff0bec3a183f117ce1cfc05c83370da61b742ec88b900b203fa0f1c6e50b2907067618aa70b2a1cfa0decb950d9506662c682d4824b1bcc39040678666019c09287650c4104e609c868c824b0ccc04e806700ba1474195804d0e2e04944de81af0e3e32120c4c04d0e2e221a0c3c1af0331049604e80670442179438b81e280cf04941c88333002a14740338aab030e17842cd8f431379061e199806703822aaa033c05d0312061c03a8067066607c40de809c83e307c41b18125072221ea0f8c18706662f144e080150a3a000c4e481c10bc2166c29689bc830f02741998bc5138201740f883630006061c4e481c10c42178402686650b360d7c4de41f1824a0e4443d809d06663df40dec5e10b36167c4de86210cca06f20c4c09d066604941c8801500ba147419582df0cc207c43108297030e0d8c8e9825f0b3e17840e08f7301b616940c481af1379062621b842d057210140c98f6f05e5061e1998bc51382000c4e4859f0382178209cc2e100e9049619981391b52016c0c481870272049404e833300ba147419581af1b520c640268163190a1c5c050ce83032a064c65280750142015c3e94319866604e43a28da8831304e4199809d1b52197c3a241878272027419981870cb236a20c3c125013a005402e86e118962c5209cc125013a0ccc11081c1027226f40f185a50c421c5c68b8aaa82732f1409281c1013a0ccc4e4805d0a3a0cac0d781390c4201346428d170bea2aac35587170fbe3a0c293818682730ccc09281c113922f1425085930c8e062409c8b7e8313017428e81af002a17ec29387df0d563c6c2fa861b1b86158c03980db04ba062209cc125066607044e485930c8e128402e851d035e2f1409c80730c3617d4355829d99321f7a09cc0970a7e04e20e0c333002a14740e086210b4a2f3c4de41c1802a14745a99004824b0274199801500ba147419585e1024a27242cf86210b3616244de8647035e321442d829d00e214b20dec05d0a3a027419985e10656167c3108f11035e1c5c08287611555049602e851d066612dc4de81af013a1c942f0832b0b3e18842c486470e2e2aac29180fd8ec2041200ac01500b9035630e86230c16) (ReplayFast.packedGroup 6 0x182c05c8a970faa1d6404f80cb0f6e212478541f9860e07e426b84d11c8604e400b83c5027a25fa176c2ed05a506360c6800b23b506361f5818c83f31bd437981f909ae005a0c6c18d0e810cbe2428706860f07e472182fc83f31bd437980170286156c17086871ea106360fc800b01660c1c0c68f3b065e222406182d305c22a5c664818106be167c68789cc86bf08c419a8015197a12b2198c5e5072d0cbe37285e50ad60e5a18ac3390b1224843fa4139951e04e2097c367062a04bc1bd430793f20ce479d888b11122a5c563856b060e273c17887f50b560022183c6d31c86132417ec56905c20d047a780750e2a04f46f242ed85c246c209fc267027d09d635d86910e7206641708f4e81871324169858105c204f406140b3801602cc2d7413785e21fd41cb40b3816604dc36b84db0dae09d4005903323b109d646389e2826f002c7ea82fa8167002c09b82750166002c16382fb066e022c09b845b051a331c425885f18421304169c4c90ad102ce0059055026e002c0598275899209d42c08381027a3d5a13acf4b020e1ce42b485811e9e0f141c190a3028610842668717002e1c54476829f1ed902ce005837303f202cc0ea86d7026e13242b484c10b3e280428e8b63101e1c720eac4f1142626dc30380db8a3a1c745f2888b112207740ea87d7184a05aa059c3c1026e13245c085690b0213e405986cd0b5a0a4c06d830c83f3281c0058fd28363060c14841a585aa0b2c0058070820f2cc43978106831b002c56340b381662e0209bc00b158e04da0b5cbe711921b5c75c8183036104de16a8071059504a68f480ed1c6d036e7cf83c10e72002c06d81210bf613f429f85110ad1036e6ff91e90e2900864f68a4b20662932005c00b0042036c1a18d1a81b719e400586d9004102ee17680ba8043036c0108345025202e41f28b270abe118c2b1867916a6160483380c10df204dc611825d079d008601081290d15008606d816b0abe118c2b181290cf22d4c010800b0a3a1c5c2c0906701821be409b818d04ba1c6c2c18f2f1af611fc36981cd04022a2c13a41938682064a094c0db001604a20cac4a700d905ae005802282532d4c7a7871a820f04f41c440db85fa002c06d834308bd036e06d81290b8a1c5c44d40db80161002052c55f08da02946fe816a816704f459840958ace3594012400b8166041c005856316a6157c072846301b602542b1855f08c6036c0728b5300ea0694547825d0d1e132438b85811f2a419a04ac67900ea3d3c12d83870992025426e85688017002c05981070ac606940728c1301360a1c45b8f2e8017002c0b3410988960652005c0b3020e008400a81090016069477c8563018e03947598c12834b2d4c25a8f508017041c0598109021e008400a85e5136627147d289b90e3a222c44987eb0eda3a3c2b18b53018e039460983911e9e10345778ef90eb2002c1bd41098cf2008405980150ac62d4c7a7810881bf369c5fa40b38166041c22581f901be0bf4010887b18b21aec6e18563034a036c12e88b70d1d037e7d080de832b232419b40b3820e0084169856301ca06546098a8f016631641ea82871cf214fc26485fb23be160216cc4c902510b4e083819505a63e84010887b1df20e4400a8563018e374c89042d3832a041c06f8cc90547171409440df81be02ce6098f4f0166099c3134195820e065414dcfa10cf106562af8d651b1e15a20b5cf4f0352391c39c40a59bfa06540b583c31dc602920cacc131bca01bc0524107820e00842b18dfd004a160421185c509ae005c664819512fd041e010855f0ac637f40834195832a3d3a0d8c1b115d10a3e59e89e6848f0f944ee4021848e0cbc010424785a60086183802083fb25b43114021972200842b14107804a351c2c040218e3603a401081fd024e157c5a98075099219bc2098569020e112462241fd854607f4084421f862607a418981ef0a2900861838020812f134c16c40218042024e5c884d480a314944ee402186622e441af855f0ac603a402887390c82299c0d4802105260a3c38b836b0536091c10f9139012e024c2e287191ea90d7e2b180e91ead0cc65c883a4865f0f0465e82e10ce2158a183caf118250bf62b1855f1aca19c2169c3c10cf10a8e0b382378ac603a460983c1197a0b8433841fd972208c20dec33519ee0d120cac5631bfa065401241a98d9a069603a856302d61ce20cbc2370df9045e57081050e9a06bc30184fd0e610416082811715c21d0c2e28569032b13dc2af4117822e1d0a0c9c46319f505c60128ad50715058e39c8c130d8204f40cb851b063a14da08bc5c50b8e045a094cdcb0ad1045e39c8581022e430438b84b3082904161a18b2701ff1cc439a82950ad2160456c8b5080ef0b54038c587058d004604583370bb2004463e860d20222c14103867d105e172c151844103f9019e7ae808c80bb0b843494057876a049401dc8b9063a1bea00ac06700e200ec02e809d0a3a0cac00a822b00ee109c38b82cb00ae0b1c0508bdd06d902860b187170cbe01340d780a11909015e033805d013a00ec0388077084e1c5c165865f002a13942fa822b01160d8c17782fb009a0b0c174851d06560bf462180ff0f220db42e2889f035e06242fe841f1d06015c37b407780ce0054115808b06c601c417782fb00ba027401d851d0656))))) (q (q (q (ReplayFast.packedGroup 6 0x65c143800b090209d2143c00b1432193c2cf82c5048a281a13ac1f70b4625ec69e898c843f002c4608717043d07e60fc8a1284e30d5c0d78a76843f002c3a68197158e10440d7821f20d217f210fc00b077606bc3a68f430b4231e4366853b063a3c5a10bc00b058a3d0a107c00b0796300a106ca5b14aa22bc4d5418786c2061a0a2c005028a309a0fcca17136e08d47e141f7942e334446441d58902002a0e3cbe7184217141c641c39182002a0cfcbe7119217141f085691e262ec20cec4e90015065e005874d118623043988bab0e6a0a545d88ae10ce2302a0b3ca15133a40343738b3882cb36b4319415181b20c4203cc6070d4a076430f405f838e0c6a005c165001601e41a281670b8a308c05c87470ea63d3c0b3805f06861cda03cc00b00be0d140b38343032e054403c81658016059c02f834308be141a0a8c42f058501e616182fb0dc60db439e845f01720e4c0a885ec8017059c02f83431a36017c0058ffd118e002c02f8165032e147403c859b194d01e638e8891159a28445218a3f1a5e28f43ac860516aa081c39f858900f100b60168029005622b445d419782ce017c1a18dae82cf065c0b3419b9e7627aa0cbc16500be002c7b08ffc831b07fc87841658e2e05920b4c3c10e65059602f8022829b0bac1c982711771048e5ad8551100903fe26480fe82370cac00a8f3d037903de0a184d70b01017e02f80f681871764059c6dd0d51017e0a680c3108e1c5c0b2805f20f638c45aa897c80bf05940a680b300be030c08d87170d76002c3328c4b0e720e8c3168c591af611946168169024610244228d33095d048e026812282cb017c061818d0237053408d80c2829b017c13a819702ca437c7b0814d13e1065e061805f0166199426482d30b0204f47c18f6c82cb1c5c061414d93de40244cc40c3818603de17d844b01ee232419b805f0d760d140598739025e32f42018665185a05944548580825f14f4237819681ef017c13a81668187030c02f80f721b2332436985c50d761a3c346873905c20a1c10b80748187017c13a80f680bf030c17d805f025e02e409cc71701b734cc2ec40c38166036c02f80c30a3a08c467b8d9b151e0bb2061c13901b6017c2b585e50e3a2244566814d13da1c5c4f78d890c0a030c4e58d6122a21d0410383f505210536097805f0272211c5aa871d11121d6454b856b0bca1c5c09b89d882730f4452689f300be04bc1238b450016286438e888b11122a5c38b8a550c0a01b64ee88e710fa0bc43fa806c825f017c06180da8213103c76e840c80db071c402405f80da04241a280b918460424165806d01b61b4c1a280b300be10bc16181390462366c19a405f851a036c17d86e50dc60d143ea80850f4a02e41f281e319e61b4c00582c70a86179402f822105a2100c09c814d025e1fec207858b033d04be01c80b9152e0bdc3c78cb70c12032a02fc0390f4a1eb405c83e50a860d1c2f2819b10961fec2c585711a1e07dc3f0860b02921fac097806100be1174356819f0c4623540ef419b80720c1c3c7410980da002c084863b0016066c61189d083371624878410980160424795414583860842084c00b0c7601b400581091452283419c89d107ca1b9438e8889152e0c541984109801638ac2c4810882732a3c09c8073236104263ea81e30016273c19c85f70e3a222c4448a9705e222f44a8819b100901b60a282cb033a0424161800b058e0a3417d834501b607e42ec83470ce601b20d2c4ed065d01b646c873f0eb2146403688570ade2dba036c0b5100e027c302854316b2129c402806d0176115c223861d09ce13120cec14505f6036c36e81f90bb10516005863b028a231a0cbc2e10a0106562b98194828b069406d86dd028a1b740fc9098828b002c0fc8a148213036c1e08b8118261b0c09e82fd12fe065a06dc0db0212046e08d8d7f21b1046e463871721bd042606d83e301ef002c0d285210dae231c31d40db81b61c5c07b8f61099d03de00580b301b6042438b83730942083c07b83370bb211f41a290df0ad617943a08be70eb201e207bc1d501ee27c48738a5281ef437c7f780f713da29244df851d181e38fc39f8b551116224422a81b50fae309456687c30cfe0b3c71c863e81ef437c07b85e521be1d043ac83ef002a38fc56b8b5d08ba11ea084ceb10166036c38b90df023604247f7856b09421794005819d142e292c529820d111622445ac8c25159a18743808b71028a117421d8535102e20aa106c6250e3906760ce88c713d9067646483c107c239d41278ba5105e218c427876915ea1c740e78a72823727cc7b08b8101b602cc631811b05262ec4169411b8782002c0ce830d0252046c6c78ce681b7002c10680db043e174c514421f841a002c06d85b50b12022a07bc9ef0a3a03dc4d940db86e6036c19b822b051a139416182cb058e150c04382fa81b7087c5138a29144635f406d89b8843f38ac2c481d583aa285a106c20d00163d8431d420d9702059c005863b07d61a5c059800b034a0834259858903fe2c444ce420d98c60f04005820d0252067410f81bb03ca01d45d880ef09fe33ea106c65f06b641f4026830d1f3606ec14980d90df2123c230820c834b002c33b418d8d760bb2059c1a5031a0bec1a280b306be176436e8c23018602e21afc717034b06340d243078c12) (q (ReplayFast.packedGroup 6 0x4461084c100d2150c16982ca80d3021c5bc836e802300440348237002201a41e9801100d2002c1e5802705f61ce419b819f0cf101a600580110796029443d8027066e01a405c8d3d05f501a6052801100d20342052c027058e021c1b7828d05f6029401c80b901fe045c34c85d8822f1b743028b2081ff0bec2a18139059502960b1802709ca0cdc045828d00220bec14e800b079601e40e78db9061a0c4c0768b3f08323924094816880f3187c8f682a2805b01e4252401181fe00440168011004e0292008c027010e048c01382c3010e0dbc146836d066e0bec1158b190a82212c7728af910be0b2c38b801081ff094c08b802706da094c16182e9010e0dbc00a833705f61c5c2ec8e95058e15142a3808706de0cdc17d8ec30116176436a869f041611f42cc885710ba0fe4006809f16b61efc0e8877517de3652043c02702b60b1c07f80870596002c5d586b882b703fc04380270596345c16a80270b1a065c1b640ff804e03fc0ad833706da021c1658ee505f5059635c82c682b7009c07f836d010e0b2c0b18b25017104761658585058d03fe07f81c303a903fe04381970821021e043820f010e009c07f811701160cdc115811d043e009c146836d05f60b540a58bd7093621d426087d71841052e5f382fa823b009c0058087022e022c27280ff06da0bec146822b058e20ec16a80410949036e06d80b881ff0674043c08700161d3407f4087804e021c08b80a58456047419b4087804e0bec146811704560cdc1b680a5058e12c416a84e501160b0c0d18086814b009c146811709ca0cdc115808b05860bec00587170bb2021c0a58b5315c206a4052873900de0d8415e414b804e085c17d412382c6100a08bc717004e0bec2ec81630219029601382fb0ac60294086cd330171041e235813a80f3007423c406980160d5c7a386c507fd009e03c800b02d6045c0918859020e045c091802700d2094c2cd871702cd009e034811700f2009c091800b0296056c11f85c50b0215a46478ed307be0434391415b8016041c08b815a820f01a40138123148208341ff8f4b11920f84083414b8246045c23c4069804e058c08b80790246059400584790cc219940344117804e00b414d8078805b002c016887b15c211cc170817e81a3002c1e5885104ea10641c4813d16620ffa03cc02702461a8a034c0d110f500b635d800b10da072a013c123001601e40348a43004e00747d9402780d2048c52187ed00d2052c0918027002a27741f88a4300f2002c08b802c8297048c0348023148601e4005814b0fd901a6005807900d205ae00e8123172211e2034c02700f2043c09180151df21c744458889152e05ac03486790b3607da034c0690246009c0b28123004e005438e8079021e3be44458889152e05ac03482210e3a222c4448a970fd63a3476187f5016a027c3cf87b7016218ca0b5c9d500461fd41f88a8b0ad60022034c12300f2002c0a58022804f01e4005802700d2007423a8fd480d3009c0b181231486002c1dd8079002a1fb4016c02d178e121a016c1231486293400583610e72157c27f85a50d9a281c16f8293009a0934121865f0402437c335402782c6009c0058a4b0776067c39c402782c601e40878123001601a4082800b19de222c5ac8e7d004e166c0fc4027802a33bc4458b5916b600b43eb83730a9e0a540e389c31d1a009a034c0790246002c0348105803a11d423c406982c6005409183730e3a222c5ac87d711223094034800b020a056e2cd8234820b002c1dd8123020a1ce41f08c6302e23c4c0474069948201a468989bd18362ba45f181b902d5009e38e88891d862a5c4488b35184a222c5ac800b080e1c941748abd03b610fc04288cd02b61fc41d9827906ba018411787091ab212a401341d38ac209fa03cc1230ada048c252824519b6048c38e888900f2074c08283f1236d074e54b898713aa0a1c8a78717144101e6091856d0246167410e81630016091466d81230e3a222c44887d7159a01e41518a171482074c38b83688547232436b83e10dd22ba203cc24519b6048c38e8891184a222c3eb8b59043a058c1b9800b0a9e0a5403c810507c22a3474c8b611d4203a415185c517f215a2151cbe71659074e86f8fef1f3901e65208d1317c601e40e9816a852b1c7444587d7134626a46108ad71d1a169421e421d82c60dcc1228cdb0016101c3928cef11162d6c10e88e7149a296c4d589c5090e137c0ed8358843b048c252824519de222c5ac81630fae0a54525821d042d0a560918e7d020a0f8400583bb0e72071c34b8c6302e226a44e18d591bfa2f22122c123048a1292058cd33184e343c17883f101610a1e4ea8d33147d07de0fb8a1884ff1d742c08143002d09d600583cb0f1a1abc3de42718ad216044b090d0848b048c1d28023043e087438b8563157237f4376421f84fe002a10ec0a50ac5058e00583bb02c61d4c609421785462f9a106cc3f13a9048e0058bab02450756005874d058a1cc2091c1c3043e002c3a690df032e048c0ea820d042e06bc89f873e842f005438e888b16b23fbc13a81f90b46262c59c8976841b293452d8a55135628648f889c483ab048c0cb821f00161d340ea8aa5041a09c413a4123832e087c7f7800b033a0054143871d11162d6414a82c5042e09141c883bb043a3be409181f6852b) (ReplayFast.packedGroup 6 0x29f40ed863102b5053600580a1155504ae00580a114b218144d78d451671028602d817111b6054c00f85e502560884050816300b2153c38e888b112222245948007184a2a5c45889d701ee049434b8c01150e1cac1d783d705ce053471f41718bca04ac11080a102c6016400f854f17fa1aac53e871d111622444448b591652309454b8cdd11621cac1d783d71aea1c2437286e3038a113c3e541538bca04ac050816300b2007c2a7815311b63604005903d0e3a300471f888b09d62ca4458836520bd054e005903d04422ff453e871d111622444448b591652309454b8cdd1162417c01383650e1a13ac6ba814d8e121b9437181c50fea0afa095c05b0142007c0b180590a9e1794095800b0bca1c744458b29116201f40a988db13ae03dc65c81250d2e2a1c600872b13da0d94270814c82a7002c2f2871d11162ca44588b5900fa1aac53e886b02f21cac1b284e109d618c471f89970da6054c0a6c9110da2108c18e8f128257002c38e888b165222c45ac801f0a9e40f482f82b119ba0ebc1b283d709de38fc7da8d808143002c6f3800b05ca007c05084a10b26002c16c8a2c8157002c5288a5f203217bc6108be711920a9428584e303061252050c00b02e2088400f816314a21c744448a9711161f5c3f58b5b16b2016431c854f14161c5c5168519031219cc05089f70eb21f5403187b90f9202ac07b81250be61a5c0958b688157002c4fb89e121e60532050c00b003e1c5c05090cf21fa0f840a98f1312ce02aa0c4c00b14a2297c80c843d184105c6005816314a21c744458b5900b226bc84b8b1901ee297c0928697001626bc528801f0cd205c46ac416380b6002c531805902c627cc1d3871d11162ca4003872b20be277434b818181ee04960928cb482ff27ac1f5824a81c30fac5c98741168a06042b880e080270fac00941798e3a30044458b59165221ac54388150e562664318836482e31c342288565087d058e52680590e2e058c011416b87e2309c5a2861702f1058e0b3801f0a9e1c744458889152e0ba47428abd00162ca440a85e511ce001c4ee81630e521cac1b284e1072218e41938a5b04c2054c1f089670da21bdc63a8171051232e4077816986821a520b3c00b14c5058e34b81531269056e041811882a70ae445c8cb90273135c13f40a1803e0d8405040df87b6278a041c15d02be0c2202cc00b0c72007c2a789c9117626fc0418221138a1aac38e888b16521cac09c840707d62e4c06f83cd0e82171436985690b0209fc1708341027a03bc02c8aad00e904e653e86ab0e3a222c594872b02be22247618a97112230943f58b5900c216942dd8aa70272012413e880b18d104e638e8889152e222c5ac803105ae1ed417883f1184e3a14095c6170421020e00589bf1176272400f854f132a1c744458891165230944e286ab14fa1cac0af8083234e30e45c985e907ad020e00589c914fa265438e888b16521aac395815f117622247618a97112230943f58b5900c217942dd8e8d154e36b404f82d7101a09f41668c6880c3057c35580270e1a181c30587f500921e7c3e187f3103e170c030825507620fc40a98d0e804f057c30f8b0104fa046200fc00b004e109c34c80150016007c43a87e1004e0a3417782fb0d560b1c16183470106227c4278833017e0ba43fa8ec301a6012401883950b7e11742a380cd0ab9020e00582ef068e3b2404182e90fea3b0c02440bf875a077470d4083902a3ad40184049816a078c5ae8d74803f002c013828d05de0bec35582c705862d6459480070aa62a24394872b01720d141c882e90ab220146ac84e506de1c5c16382cb0822161c0d7836105aa062442d80d7175a31d400f80be804f002c0248027225501fe68a8172804f0124013800b1955012634c8027804e284c50c8015001628744db8bfd13ca1aac46585e514fa1c744458b591652001c40a872b139e0ebc11a899d0c620462013c00b004e0124615405f8e3a1da41ed4049804e01240058aab0a3a1c7444588910ed22d645668b8500be01fc5fe834c80ff2ca440a89f314aa0aac3028207055d017e28e805e8093009c095804900fe2ff438b863a80ff16247c740498e2e01a2013c07f1606002c03f815b02720124013407f8016056c09c84070bca128400a871d004e222c44888db14a229345248b29184a2b3476488b11d6a3ebc5aa80310e7e020c0d381b50b12190c383820b00fd020e0418d390349009e203871d11162d645c2805f05d21c744458b291d9220544448a9711222b346128027157a3a142848a550d563ad401882e303c61c0a02fc00b0e3a222c5ac8b8511222b346a28a591f521d04705873f0c0a060c286805e82b7056c38b8ac682b700540ad85890e2e288a0adc7170016162409c81fb082219dc46786ab0e3a29f4013888b0ab2267c5ac800703fa3f0432f836113a2073c53d82dd024a0b7c0f84139801604ac55541298016415a043c81518d6306404341238b7e1dba069c3af0b82034c3cc4117875a077459b40ff8b2e000417f40d1875e376c5ff40a580164222043cabd06f901a600581fa804f076c684888b16b22ca45ad86df102a3b24318870f00320cb424440118ad20d0438a400b801600445d58011033a00440cb802703860042013c027051a0b1c16184e5004e0bec043836f066e2c64425885f0116))) (q (ReplayFast.packedGroup 6 0x18ac07f839d044203fc6fa84070ad609d446b8d2f147e290c39f871d16aa0ba40c1888b11220fdc0688b29184a22c411fc2870d6218f207fc23f01fe065c1a4807f030a1c744488acd05d2222454b820b064a03cc10e873f0c8617146f781dc81ff08fc0878407013b027407f88d71a5e28fc52189a31e6e1cfc38e8b55008a060c44883f7159a04ae134829081ff03fc6d489c1138a163c39f8cef16aa098444840ff813a03fc095858f04e104ae4d382e91d8603440eb8aa71d1a1534358812a84e3027438e86dd16aa224439f8261984a2b342e485cb0dba16942f58ed10e96027c105881702e503fe04e8a5513561c74174820b218a22440eb83f907ee2cd45668269013e0b043ba80ff045905564ee8155135508fe00a8221080e08fc10e8179030a059c5aa82610e3908fe11f8015051209c44de4289880e08fc0d1801506c2088413a88d71a5e28fc5218b550e3a0ba41fb83e1111622440688b29184a22c414384e1084a13b2143c03105c609bc3834275847e0054138c0550442101c2cd85a5046a345c5018a070e3a1b745aa826191221cfc61285eb0e9508fe120823f04ab072c126c18504872d540b342419382271469989b0847f08fc6978a8b13a908fe00a80550b36169411f8d17060a273211fc633194e2a2a0edcb291c2a3a44284401f846a007a07dcb290eda03ec75e41c79a2e10420e0cd170b2605c20b5d1cb01471f5c05141398d2204e400b401f933a007c50b4159800e1f8417583f1022f2a2c3fa8ae3072d03ee7518cf507e50296052818881e3132413840bf8992096413840a3871a19f2045c59b1ffa26dc0c483a702b1011e3b4817e807f270c59d803f13e1007e051871c800b001402a83450586007c0cf8347008d0016203805500021794161828d033e0d1c00f854f047e0b2c002808b066e045c193887505f608ac5f385190e06173c69c80850f96071458c884b10be071a002c0550002075400280ad81ee1a4465c8017063a2d0a002c055033e0a3416182fb0d56128c05c82eb2276001c002889f0fc2213c6b087f502d5000602a800103aa0d1438b85171725000602a823f05960db4161828d003e0bec0ea824100023b9419b4001833e0bec35582cb0a2e101c1b683470a9e090c44f88a1109e1f643f180bf184a220c77881c10002076c30f8149015a064c39640018a32317c04f87b7010a1f2c17484a30d56071417a8709064a14c407880f901f616f40008149001e152473142458dca078c17a83f90641090e0cf82fb102a0d1c8f08c6b00620702120c5170a0d08fe02a871703a9088e1118ec10109002e005857a847b002c2eb423780162202117c00b0cb9087e0058966843b002c6a2421780160902109c00b0915084600585f2841f002c1a6420d8016392a0fec00b1cfd07ee0058bfa83f3002c89541f7801633f20eec00b1fd90756005842683a3002c81e41cb801643f20e1c00b21e506e600588ee8353002c1cd41a78016297a0d1c00b05e5067e00582ee833b002c4fb4197801627220cac00b132506260058a1c830b002c52c41798016291a0b8c00b1415058e0058a2c82b7002c36840bb80162942041c00b0d9101fe00589ae80d7002c4f04055801601ac52889bf01422924526871d1116001c4eb8b291162224c3b68b5b11b6007c2a78faf00061cfc52585c500fe02ec4f68055150e1ac42b4811904fe16041a08601010603bc3af81cf042502ee0058a49149a3ebc528871d0e7e17140018a4b16aa0f84445800713ae021e2b4827f05c246ba03fc00b16aa294438e873f0306222c59488b111222b3461288db1832163c635814f1b0600d469c82a9102e01fa035c00b0176028467e8aab0e3a222c4448b290fae2a5c0358a5914aa0534003881518d63a3444081c714a6021c0e98022810f0a6455e854c80d7002c05080bb0e3a222c5ac8b8511222b345558cfd0c0a081c035834d111a43e4594881518d60df2035c00b0176028438e8891159a02243028207184a222c5558cfd080e021c7e68a630e7e382c2e5808500d61f2c40c82e9167220146fd8442810f002c38e888911222b344458b59170a2a5c594808719f905662ed8bfe829b1ad4095c5bb180103fe2d2804a8177002c2f280a1003e153c0958221029a2aac38e888b16b22e140ac80ff021202ec71340ff8c0a1c744458b29102a2d643558a7d0a521caa05dc00b02b2153c2f2871d11162d645c28327000e22042518a5b017613240e9856904ca0fec17089fe8177002c38e888b16b22e145ad8e7f056e1c7444582ab0c0a2ca440a8889106a22445668b5b0a12006401a80ff100a3c0424180ba82b3002c2a785e50e3a222c5ac8b85064e001c4408b29102a2244612822114aa294c5fe86ab14fa389c395815f0232009c1eb84e11aea1c2436981c512221f2c1a08423047a0c745dd80ac82131c744488acd0112222c155860516b22ca40a988930eda056404c83ef1d9e061408441598c0a081c044850900c60eac3e8815917fd054e35b872b04fa187a0a6c00b0142272400585e514b2181438e8891159a0224103814d0ad6298c6a28b5503621cfa0a6c00b14b2181438e8891159a022444588ef145a298c6a28b7116aa1cfc0c181948257007c2a780a10bca04ac0a6871d11162d645948b5b170a054c2518bf71355054e40a8a55134e) (q (ReplayFast.packedGroup 6 0xc0c3078611019a0032007c00b0bb2027c1b7800f03aa000400582fb0dba067c26480a10b620cdc30680a310ae41c2050c07d014205dc2d340a180fa0edc31b409f801e15ac00582fb0bb21b740ea80010bca067c04f85b1066e11f439f87411d8606c204fc01f00fb13243a3875680a70a9c00581d5000202fc00582fb0bb200040ea800f0ea215ac36e85e5033e186c761874107c20fe431b85b1066e11f41488c7c803f1afc194400f8016036c17d40018002094c38b800e800300040078d170eb5003e000800b06da014c00f84a5003e002c007840305f6176436e81a300020db40cf83010e820f8468b82d5053e037419b807d0392322c20e83890472349a03ecb4304ca0ad41c78c8b0869007e2b5800b001e100c17d85d906de1b74000836d05860d1c0cf8ec30e820f841fc807d058e166410586dd1832007c04f810f102e227c5f5817280fb002c17d85d9033e345c16a80dd066e157c2ee825880a70b2c2c682d50b0a345c163400f8016067c1a382c305f60db42ec800f058e0ba406985b904421b74203805310ea053c76182870d660eb4737827716ad014e594810f003f2a9c7618c190169003e00582c3033e0bec1b685d90002345c16a8221068e101c29986dd154e3b0c60c873f0e8202142f3874b022a21d435886b3165231ac00c400b802a002c050801f001e01a400f81c102c5007e00a800f00a61044029800b0142003c00f4053801e014c4dc8fbf1372002c0508d170a3d014e07a800f01a22b1c38e888b16b6014c03e80c9035e002c05085630abe096406380e508e62e0c03a81cf22be03dc8b781831d0503460c380c9035e03d400580a1001e345c38e888b112222245948b5b184a2a5c458802b05d22af476180ff0256146405a810f01a200c427086b11ea6300427587010da607fc15c80d718d904ae38e88891d862a5c55e8891184a222c59480c90bca28341cb810f07c2078c13780b50e7e1c0428185c50d2e08f40f890d3068204aa07fc0ff2129061e06481af01ea002c050800f20f619dc68b805304b203dc741861b03d645bc0c1cead09a23aa207fd17d014103d607a800f09aa002c0e380a081eb003c00580a10192061c56383610cb209640f382df0c3503260078022813b22c4635804b9d1a02d470b8030801f1c5c005c00b009601fc0c28197001e06541a5871d1112224456681b9043a1cfc3a08183152e0d2c174820b040a09a405380f50431012e005800f032a01bc110800b030a065c007819506961c744448a9711222b34612888b16b6015404e85e5080e15ac10e80c9192602fc3a08197032a0d2c39f818300aa18640b381890426366413e829103c22d743d787cf0095021e2d1818880df165c0b1400f8016065c00783490e3a222454b8891159a01fc0c281b9043a1cfc2e2806f008a058a037c20b0632029a007c08701fe002c0b38185032e06e404e821d038a058c00a871d16aa1cfc174889103060fdc2e68acd013e01bc7868c93001e069c2a58ea4838b002c10e808701fe059c0c2809d0ad6005438e8b550e7e22440c183f7159a179403782910a1a07ea07fc00b04a9021e00a8054809709ec0e287068017005400589c1009636a407f8b5507c2000c4e1873f0b8a021a005c00b054d075e5a18138805700a40158b82834b02d416481a482b317dc467401f9a2e1352005c56b01fe012c04e85e50992007c38e889111123b0c6128a97157a0e5c1f08087001504ae1db8c750e29002e5298767001618f200fc09d01fe0154025801f0e3a2244566856b0bca101c36e8b550e7e0f840aa8159025602fa0aacb550dba1cfc0c1871d11162ca44588891159a30945ad8eb51d920ba41fb8b0705220554105826882b3060c839826907ee0a42095c61b04b207ac8b7401f8096027407f805504421c744458b29116222446128b5b080e007c05f82351d6a3b241748b0702a9007e00182211162101c1b0806f04e2238c00f82b71d6a0552087c8b11d6a3b2401840ff8482012c08780ff0e3a222c5ad8007161227644cb89d10dba011207fc221021e012c04e85e5080e03fc4ec8a25000e0fc466287e10ae2457207fcef90e3a03fc068888b112222245948b5b184a2a5c4588b09116a1fd40aa86dd1d861d24276410f80960274087871d1116001c4ec899711222b342b585e50dba2d5439f818304163b0c09541558dba3b0c143410f844215ac025809d0bca101c07f815913b103fe77c871d01a2222c448888916522d6c6128a9711622c247618ab9157a1b7411f40bf9a2e03c2037c361035e0c7c63683b901ad012e4e2806f06920154130810f14aa271403783490e3a222454b8891159a2cd40aa89ab00aa02742038c3514b6086c10581d7232e2af4134809f05821dd411682290096073c25085930cea3f5405f8a2880df005403740fd8b9e0fd43a1406f80aa01bc51486770b2603fa037c09d00aa09841b081af138a03f430d830500e601bc16f89dd1ea610b41f090c118da0ca207ec26106c206bc7ea866501f909c626481af0c3603dc2fd856905b6144400b4261931e193c2d580ff9a2e281a04ec0ff045e03fc6fa8261013a26f446b8a3f1486268c79b89870e3a0ba40eb888b112222240688b29159a2a5c19280f50dba2fb4649860f001e00d4358872909d638fa04ec261080e16a404e426181fe) (ReplayFast.packedGroup 6 0x7945a981cd04ba35ca00ac717000d004e38e8b2b20bd001e00a8007030a070c1214007802a211c1f3800711be27640df8a54800f005442383e7000e18645aa89dd11ce004a01dc0011bee300a00ac015054d006e000847308d618a400d4029800206b41e480e902da159c75f8106802b1c74444856b002a00a42f2803a80530004014802c80570c340004029800e003c68b80f1074900560148015000d006e046909a802b00045788f7f03ea0f1c124897b0b562b3a009cb550e3a335c445889300262ca43b68ebd19ea3a8c27983f280171c7466b800b1116004c0ab8b291c1e3af435a811880270f947674007800e0a9a004c1270001001e00380090036211c0098a4913da275c46d80148027002400d8847000e08dc01588df002627ba015c009046e15ac38e888b112222245ac8b29159a2e1470781db007500262b5806b0012179401f401b8ad6006c2f2802b13ae00fe38e888900770fc41788a97022d00ae003802b005f000450a802f0b4600744c5402b80361794003856b0c0a128c38e888b112222245668a970112081c015803b07e201b201dccd1026d00ae00380298002273c2db85a3003a25ea00dc001000e00b200aca1316aa1c7466b888b11263b3c2df80fa80272854005c3990e3a335c44588931d9e16fc594876d1c1e33cc6118b8906fe102a003c00b000e0614035807f039645ca003c00b0e3a001c000888b16b213242b1855f08a208dc00985690e8e35942c08d73024e419c0f4825d1645002e003800b030a02ec302806b0bca15ac38e889111122b3454b8ddd040e0bc466287f50521002e00382370e3a222c4498b590eda157c22885e50ad6004c005839919e62e2461183e50816143c1508290802724d47f7861d2049002e00084c90e8e127c71340078ad60024003800b0e3a222c5ac8b8511122a5c4488acd0026292421589a480272ca47078013147e3c240a68e151d220bc474285c90201004e5948e0f03b610ac4d1400b80021c744458b59170a224456689d9132e27544eb88f1154e30641be85bd17fe0e441d589cb1cb646da004c06b02f2072c38e888b11122a5c3a08e910b520022003c007046e0e6420388470e3a335c44588931d9e2d64594876d170a3af4205840d1d4613cc01881b6800f08dc0038001172246d2003c001001e0d5438e888b11222b34003849f00e60b840058025011e0aea003cb59170a3fbc003859c801f2e44000400b8ac21d1a003c00116522d643508a531482054c0ed400585f2000600a800b05f600041a282c3068e067c003863908960014174801b049618643ec87e300261ff45948a87176a22c43ac8b450fea1ac40ae8100801700540058001138a26cc0cb871d11261db43ac8029132a0b4400789b90faa146403287a91f4a165c7678b671ded003e000800b13662714014899505a21c743ac88930eda222c5948197117615ac7d28ecf1bf22d143a1840f0132003a014c00b138a00044d9871d000e01640cb88bb1f4a1d043a182091b4e17144d883750021003e02582908017002c0148189001e04a2014c00b0002147402a8d17001e00040ce8b930352171404581dc801700a401d800b074e000428e80070e3a222c449876916522d6c3b68a870cb600ac5c487590d2e00fc04e818102fd00ee00580010a3a239c79c824b05d2006c3f18bbf015e044c07040299df20004423800b074e147438e8dd30ed200a4125400b8002002c31d800f8e2e001a005c0010a3a01540038d170e2e0a3a003c00100a6000400585e5001e00ec02f8007016a27942c480a6816b001c02f80010a3a00ec00790e711be28545d282e907b6006c2d187e3019a03845df40a7800214744f7815513c9017e00380010a3a00ec00780a721ce237c02f40078002147401d800f11ce2d2400340a78002147402a800b0352362439f85c51a2e022e720856880170004005805381860bea023c58d0595002e000851d001e00ec00588d7008e066a005c0010a3a00ec005808a8077000400fc2110499002e000851d001e015468b800a801f0004718400b8002147438e888b16b61da4015817f0b4a037a003c0011e72092c4f94001802a002c00082c7003e0b2c003822b001e0dcc19b82fb0586067c02985cf0b9a0ba476180d30075014e005800702960cda000c00b00020014003822b001e0cdc17d8d1717ce17142c08569027a2e9c3368dfd0ace11cc2358f5300ea1c5412d88e08077150c1748347033e02d43cf810f0266227c4518d770f2218540658316801f002c3774007800a003c0008007013e3d4c02986910075014e04f8f53019231b2003c00b003e0b2c007863905f60b0c0cf84030172088417580070fc203f46b0851900c601943dc87a3198a343c0a280b10aea1fba00fc717001f002c02982c7001e0b2c00f86f0813f1af417086910331007e00582c305f6014c163800f033e007c2d883370bb218341658543068e067c17480d308ee398c63e889f0b7e173c2e682230ec5007e250800b05860bec02982c7001e027c05c82cb0a86176436e81d5000217941a3819f003e0dbc174820b1d86034c59087410c220fe40538877113e376408785190349029e3f18beb014e0a14321401f803e028c7a98075019304f44bf813881471af4097409f859617641a3819f05d60e7c07e8d610a320c2c44f87d908ee)))) (q (q (ReplayFast.packedGroup 6 0x29f4168888b1122224c2df85c1165230943b691a717d230e43ac86e30bbe00d61458099081d002e07d800500f2003c2f2801d13ca232c005899d14261c74600888b11222ca4612872b234e17c41b24005807601640978221012203ec04b8589007618e4028801d1446279c467833907d63cec6008ecf111622243b485bf16b22ca454b82810e56469c3a087b5000a00d401b8244812f03ec048803b00b204bc1108079001e01442f2801d13ca232c5068a13121a0ce479d8c01111622245ac8b29152e185c39591a70e821f541b281e309de1eb40608622806f115c01b409180760164097800f00a225e407d80458d5615fa01dc051001e007401d91850122051c0228589012d03ee0078090812f3c644f3404582b2283450a8ca7008902460288676807700ec028812902662b1a01dc051001e00ec0fe4051800e01e40488145003a014467b871d11162ca43958391099203ec1698581035217f427c813d022a01d40908097016901460a280070122014400e813502660e4439591db1c66227a0a2c007003a01e4048869701f706a426482d30b0203dc2fe85f9027a13d428880db022a01d400b8121012e095c07d829681231c5c03c801d0352132400382d301ee17f42fc81ab174e13d428880db00ea005c12b8387125a3eb415983e71e7622445668091028a06847f341458022024c33a409180b202443d9407980b601e209dc697024a074203cc00f003a3ff41f58741194e166c697400180f2000206ac2a30001001600280d480af015c000406780ce0002081c103000104de57f8000826b3b84000413182620002099c895000104460888000825f3ddc000412b88360002094c4930001049e25d8000822f3a6400041159e8e0002067c0cf000100f601e800082271954000408d811a0002075c0eb0001036606c8000821f305400041079c6a0002082cc6f00010106020800081ff2b9400040fd82ea000207dc803000103d66cd800081e3001416b40e98d420002073c2330001039623a800081c70dac00040e19f36000206fd16b0001036e730800081af2c7c00040d38f1a0002068c0e90001033607380008193038c00040c3951a0002060c00503bd02d61898000815f0c3c00040a7877a0002052c3bf000102761da8000812f07d4000409383d20002048c1ef000101ce0f2800080bf0d54000405986b60002029c3570001014600080e714f2186c2399166809f017c563404393e20014303872902be001c1b9886b198e2c040a98043009e0b5c41287c907d62e4c46384e30c2e1bac7c6401d80020d5c00383b5003a0c3c04880d9012606bc07b8097063a04d400b401d8002001c23a8051003a0622028c00100a6001c04985e508ea101c00e8058805f0144473401d8002001c00e8475005d01664658a1300e6286438e8a7d0d56222c448888916b22ca43f58c25152e1cac002805881270004082800680a700040038475046a0104017cac70b3e1c5c106400b80a62792003c007001600bc118407b841e0d4410b402f801e001c0058f650e2e001c005884706720f9a005c007005e002c66d402f800200bc0058007003a01cc2cf833d133501ce19e899c807716240fc402f8016440c003402d80c22bb41a9807a801700b400584cb0002002c0208ac70e2e00b2005c007001e002c1f8833f005a431c3a0804b186d00b6039809301160294016823a8017002c003402d80e6024c0458ac7000e00b4039809301160cac01d802f1faa000c2d7403b800207cc0d7803b0d7a18d427d84690bf605445bf826315fd024e0008073000e02240fc80410b3e0832039c0070656003c044800103e60c440748f7f00e6127a047c5a303f100b601680228097000460a804a805b1c5c003802d01120e94045c0010cca337a044c33f042d00b60008089092600b2044c001008207dc2d2820c80db00042d9806b893e0002030c07f06a60652029c34f1339002e19f897a800f002c38e8889152e01ac0038cc51a1e1c5c2b88162807f2bc4000401b8002196466f40158002359c029801500ea006c12e864b01d50056000848d0acd002e01f800b002a017e0498000807f002c01f4051962e3372025c053093d00fe00a8ac68017002c68b804b002a00fc0c680510b1208f2028c0150016345c030403f8002001c00586570caa345c0258717108e1c744448a97007e1a5c030403f8002001c00586571f2218bc237846503da01d476b813b018a00fc0798bd8807f002c68b85568017012c0058935002a017c000804b0016005401f86670e3a004c4458391189e2d646988974807f40e4445888916522a5c82f90d921060142005c03f002a012c0ac806d0cce1aac005406d807e0054030403f8002001c02581930e2e00fc333871d111622245948a9717220dc402886ab19921cac2e283910ad216041b5830f05c21414060403f800e00fc00440618096017e38e888b1652017a005c00b13b9017e31d8ebd0aad002e0258a4d13e6091c00540558d4e0002025c0010096001c00e84ca8097000402580071a2e087c041871d1112007438b8a970012026c12e81e9039a080402a40599d86018202acc272119012e00380550096132a02ac055000e345c02587170abe11441d040558096001c2658001000e014c6b9812704ba07a40bd868e80a701cc0c8404b803a000201fc001042a) (q (ReplayFast.packedGroup 6 0x141b780f90676343c59287e116b22ca4394872b1516331462f8563004e078c2e280c70e16052405e8580800b00b4002801b004600b4001802f0026001400d834501720e6432c803104421cac6118c3119e6227c44c86e50dc605f43f187e900ca018c3d187b9023602c2002c003003a0b540258005058e00b4001859906da00642c382cb09920042002c02d009601ac0028cb90dea00ea002c02d000600740258717059601ac00c804d055a16441b68005027209940b4404d819a04c404a80a507062aba025c01d009600b40018683000601da025c02f000602e4018804b068a33cc61885c50ba9012e025802c803b000c00e844b009a00b40018019068a2e4c2e28010809f00b40c98004809b004c0178003005a00741a287170596197c14680b900722f6c1cc8c2319e6227c44c86d30a2e1f8c3f48ccd06f20ab4127804d00b203d434a8169155e1a3c07082e101b2049c0ad401d805a000c38b82cb009e007c00e8164809f00b4020804b099500de009802f006a227c62f830a8063004c017802d00061a5c3558107051900b600180130bb202cc001802f002600d42ec802d05aa1b7401b85b1066e0374027836f0e7e30d442b8beb165221dc8608ec31bb21a743808c1d173e06d40188364809f000c0098037066e075406b829c806f0144153402d800617640ea8037054e000c264804f005a0cdc04580130006183436e816b06dd00b60098003005a0432027c013005e000c36e85b1005a017201bc00306da176402d8037002600bc00186dd0b620cdc30680550172027402740378026000c2ec86dd03aa1cfc3a085c507c20fc405c80370041014600980030bb21b74028805d80061bba02dc0031a2e0752009c00305f50016001844b002603bc002401381b61d0c2e280130e29013e001802f058e3b7c3a088a107c22184027838680ab000c01a802f0c1a0b1c2dc8edf0e822284430867f183209441bb811f02c2398a027c24f0cfd00c601780350b7e1704018404381da02ba01fc00f055900d60018346805f000c0cf400b904e1c12002c97f07122d1c2c04003800a000c0ca80870006001400581950b56345c0b840038016000c00284b88047041c003c6bd18da036c09e897f0069000e1538023001643041f08007174a2cec0018f38800f001c002809d01ae045c0618283027a00bc05f80ed00aa039c0778075099a0b4a017c1a321d500b6050807d014e097c0408e3a80470a9c011854f00ce00bc016403785c21af40c58e670ab6131c077402f8a9e001432690e700d100b6002864e8047019c0118a19142a24345aa402380160014003802304ca00b406d81031ca60344636402d8d7a0172011c1d3000d008606d826a802713342b4400b800a002c0ca8013010d007e02281388027002c010800b003e002c0b38005000e004c01180ad003a018438e888b16b21f5c05540238016008a009c0bb030a08740094023800a08ba010c005032a1c5c0374013800a00dc03f80612239002e002800b0026132a00cc0730665004e00c89350016001438b802d19b61c74009888b11220e445ac8b29184a2cd4017802306e2038c01080e9039e296c4c689f1144e26a45c785910a323612011c01900161c5c04180230e2e001c0278009007e026c0498fbb22de034c37f8ea8805b0064003801d035200840058717000a40e44448a9711161f5c5948b59126a08c400981410086171401687550b010066003800b0e2e001402d801919b61c744458b290e560e4403680ad004501b6003800506e2038c5b0808101521a5417080fc8033002c0038717000a006407b81391972042c132813702d20234363406b821e015a02dc6970276015c024c8b90077050c01ac27f004a2d1c17080fe805b24d40028231005a00d43248f0e806b181c433402d94822df4513401980b6002e005800706e600d449a8fef007600b40098c010e3a057c445889116b22ca43eb8c25170a054c30e8b01006203c400c881d21be44e486084e307de0fb4573804914b500b6002802c806b001410b8035000a085c04780670352001410b80070b5207dc26485630bfa03dc78e4069800a12ba01ec09d007a0ff409f400b800a085c005808e80cf001c028c1d3008b0fec13281168017002c0028217006b165c0fe400b8016001401a8fef006e01ec433803b949a29240018a4a806f00740034035800e002c00280890e3a222c00e8b290e560e4400381d312fe09940408695026e1364008401d825601b2005c01d0d56292449a8697000e2d541f5800b13d9007649a8697044200140038a55149a002c03d88e7021227ca005c09d00be04ac03581050222019c0c58e5304fe119c6694005800a002c0c28717001e01a2005c005003a08441214005800e01e400e800519ee00dc600800f00a246144458b290e560e4402280fb0bca2244612815900763ad40af800b11261db404883a9006221a45f482d10dc600d40f1409186e62664078826d1bb201d404f8d7e808b04f406481ab02d900ee0af89e5133a17c41d48118806f0074028800f000a33dc8c280fb006e162434b80fb003a01e4028803b0bca001c4f3823d07d61d64092816f072d00de35986b102b2279450683eb0eb214643ea8ecf0201002e07d800b00a2003c02289788017002c07d80050b12014400e8a2313ce233c3318f49133e) (ReplayFast.packedGroup 4 0xb447358ec312021ffc3fe824f0fc62ca43f5820312a239ec6328b450fea03cc100812d016e0c2c075800d058e10e404680c4802300b400180110e2e0b2c00b82d500e200b4007802918da005200bc02d001e195c051811301be12e2008c00306da004416a801b008d00460168003001e345c38b811c801f00640078003002600bc00f834500460f84146800500220dba007c02d0eb6000c009802f00320a34002836f001e005c1a2801d00460f84008c1bd00660e4401286ff031e099c0084025805a1bd401688b904ca25fc0b4869501de0b84556815a8047000c0168013005e00141b782d1051a075c3698cb918f60e4437b401d805a003c34c40178032007c02281d304a5003e0168013005e000c00c828d000a0dbc0c9800f055a0cec00b8345009e112c1b8803304ce0e44040868f16a603f200bc02d00320014056809d008a015c01e81a3043e32e400b81b31252108c2198695070a009200cc00300320b1c00e82d500361c4200ec0030942006416380b900360b2c01c82530bca00bc01a800300260fc4002828d0d560dbc6b0854318be1464042830b006e209c4508899109e1f8c3c88c2505ee18240658f0b0646089c11287090c46117429a401b8e2e00b200cc003017200e401f802d000600bc00980350e2e0b2c2a7828d0d56))) (q (q (ReplayFast.packedGroup 3 0xbc003800d0026003c05c84e5051a101c00482c700220dbc091800103b20054450886101a90056001800d000a00bc01a828d1876417c2e080f08023000c00d82cb001e02e400482c70de2001402f809d0082033c02181ba801300b40098003000e0014006800f01721394041828d01ca1c5c00081cf073a135401680f7013a02d4068802b0136002424e8ead22de1bfc29d8416801f004c69e800d800a000c19b4007800a00bc00185b0800b0034002800f000e00b4002800d00920492006c02d0006006c002800f00ae007c35e85171fbe0082002c013005e00d400180b9001e00141b7803907e200441a281bd0732) (ReplayFast.packedGroup 2 0xc0178035001a004c003800f058e002438b82cb06e6101c1158b9f183a3a5c75a815f01e209cc13c800b0d0219fc309801180263b0c28c8c5f092a130a005c00500060034009800704561f5c43a851918be088c005400f805a002400080e5097100260018013053a0032000c003000a08ac35480050006)) (q (ReplayFast.packedGroup 1 0xb1c2c38005000e0034001802d0002002438b82cb001e0274115800b114221843a083e1070e093c340867f0c26004427084cb00a60452005c005005a) (ReplayFast.packedGroup 0 0xa000c11586a9005a000c38b82cb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473393 : (runProg 6 (evenMask 217) (s2473393,get4 s2473393 0) p2473393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h110 h120 h122 h123 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473393 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z4106,Z898,Z898⟩,(R (R Z1583 u91 91) u127 127),(R Z2486 u108 108)⟩,⟨⟨(R u7 Z296 7),Z3837,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1077 6),Z1754,(R Z2724 u61 61)⟩,⟨⟨Z501,Z3948,Z501,Z501⟩,(R Z1291 u58 58),(R Z1952 u110 110),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R u123 Z2216 123),Z3380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4124,Z951,Z951⟩,Z1625,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3877,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),Z1799,Z2758⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2003 71),(R u123 Z3087 123)⟩,⟨⟨Z769,(R Z4039 u45 45),Z769,Z769⟩,Z1490,(R u44 Z2238 44),Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,Z4142,Z996,Z996⟩,(R u1 Z1653 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3912,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),Z1852,Z2787⟩,⟨⟨Z619,Z3984,Z619,Z619⟩,Z1386,(R Z2061 u120 120),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z806 1),Z4057,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,Z2348,Z3517⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3803,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,(R Z4162 u120 120),Z1041,Z1041⟩,Z1720,Z2687⟩,⟨⟨Z457,Z3928,Z457,Z457⟩,(R Z1212 u120 120),Z1905,Z2813⟩,⟨⟨(R u70 Z661 70),Z4002,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R (R (R Z2165 u105 105) u108 108) u110 110),Z3321⟩,⟨⟨Z868,Z4088,Z868,Z868⟩,Z1534,(R Z2432 u127 127),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4110,Z905,Z905⟩,Z1589,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z302 71),Z3858,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1093 70),Z1769,Z2736⟩,⟨⟨(R Z524 u91 91),Z3954,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1295 u58 58),(R u7 Z1968 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4025,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2226 44),Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3690,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z973 u52 52),(R Z4128 u120 120),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1629,Z2583⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1127 7),Z1812,Z2762⟩,⟨⟨(R Z578 u108 108),Z3970,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R u27 Z1348 27) u59 59),Z2014,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z777,Z4043,Z777,Z777⟩,Z1496,(R u44 Z2242 44),Z3472⟩⟩,⟨⟨⟨Z162,Z3767,Z162,Z162⟩,⟨Z1001,Z4147,Z1001,Z1001⟩,(R u65 Z1670 65),Z2627⟩,⟨⟨Z424,Z3916,Z424,Z424⟩,Z1170,Z1880,(R Z2800 u120 120)⟩,⟨⟨(R Z628 u69 69),Z3990,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R u57 Z2078 57),Z3302⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R u63 Z2390 63),Z3524⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3816,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),Z1725,(R Z2694 u120 120)⟩,⟨⟨Z466,(R Z3932 u120 120),Z466,Z466⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1918 6),(R u63 Z2820 63)⟩,⟨⟨(R u70 Z673 70),Z4006,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1422 u91 91),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3333⟩,⟨⟨Z876,(R Z4093 u45 45),Z876,Z876⟩,(R u27 Z1540 27),Z2437,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4115,Z921,Z921⟩,(R Z1613 u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z310 71),Z3862,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1100 70),Z1777,(R Z2750 u125 125)⟩,⟨⟨Z528,Z3958,Z528,Z528⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1988 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4029,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R u44 Z2230 44),Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3701,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,(R Z4133 u45 45),Z978,Z978⟩,Z1636,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z373 1),Z3902,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),Z1837,Z2767⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3974,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1378 27),Z2025,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z786,Z4049,Z786,Z786⟩,Z1502,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3495⟩⟩,⟨⟨⟨Z189,Z3780,Z189,Z189⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,Z1693,(R u123 Z2640 123)⟩,⟨⟨Z437,Z3920,Z437,Z437⟩,Z1181,Z1886,(R Z2805 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3994,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R u44 Z2121 44),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z847,Z4080,Z847,Z847⟩,Z1525,(R Z2404 u45 45),Z3550⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3825,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1733,(R Z2699 u120 120)⟩,⟨⟨Z473,Z3936,Z473,Z473⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1924 6),Z2829⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1426 u91 91),(R u44 Z2177 44),Z3351⟩,⟨⟨Z884,Z4097,Z884,Z884⟩,(R u63 (R u27 Z1547 27) 63),Z2469,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,(R Z4119 u120 120),Z937,Z937⟩,Z1620,Z2541⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3873,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,Z1794,Z2754⟩,⟨⟨Z555,(R Z3962 u45 45),Z555,Z555⟩,(R u27 Z1328 27),(R u71 Z1997 71),(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩,⟨⟨Z735,Z4035,Z735,Z735⟩,Z1485,(R u44 Z2234 44),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3742,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,(R Z4137 u45 45),Z990,Z990⟩,Z1640,Z2594⟩,⟨⟨(R u1 Z383 1),Z3906,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),Z1848,Z2776⟩,⟨⟨Z612,Z3980,Z612,Z612⟩,(R u27 Z1382 27),Z2039,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4053,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,Z2341,Z3505⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3787,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,Z4156,Z1034,Z1034⟩,Z1705,Z2677⟩,⟨⟨Z450,Z3924,Z450,Z450⟩,Z1189,Z1895,Z2809⟩,⟨⟨(R u6 Z648 6),(R Z3998 u45 45),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,(R u44 Z2128 44),Z3317⟩,⟨⟨Z858,Z4084,Z858,Z858⟩,Z1530,Z2413,Z3566⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3829,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),Z1743,Z2707⟩,⟨⟨(R u27 Z484 27),Z3944,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1269,(R u70 Z1941 70),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨(R u7 Z697 7),Z4016,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R Z2196 u59 59),Z3373⟩,⟨⟨Z894,Z4102,Z894,Z894⟩,(R u63 (R u27 Z1553 27) 63),(R (R Z2482 u108 108) u110 110),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z900 27),Z4107,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2487 u108 108) u110 110)⟩,⟨⟨(R u7 Z297 7),Z3839,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1086 70),Z1760,(R Z2725 u61 61)⟩,⟨⟨Z504,Z3951,Z504,Z504⟩,(R Z1292 u58 58),Z1958,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4022,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R (R Z2218 u105 105) u108 108),Z3382⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4125,Z952,Z952⟩,Z1626,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3879,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1122 7),(R u44 Z1801 44),Z2759⟩,⟨⟨(R Z575 u108 108),Z3967,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2004 71),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z771,Z4040,Z771,Z771⟩,Z1491,(R u44 Z2239 44),Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,(R Z4143 u120 120),Z998,Z998⟩,(R u1 Z1655 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3913,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,(R (R Z1874 u5 5) u45 45),Z2788⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,Z1387,(R u57 Z2067 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z808 1),Z4058,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R Z2351 u45 45),Z3519⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3805,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,(R Z4163 u120 120),Z1043,Z1043⟩,Z1721,Z2688⟩,⟨⟨Z459,Z3929,Z459,Z459⟩,(R Z1213 u120 120),(R u6 Z1912 6),(R u63 Z2814 63)⟩,⟨⟨(R u70 Z664 70),Z4003,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3324⟩,⟨⟨Z872,Z4090,Z872,Z872⟩,(R u27 Z1535 27),(R Z2433 u127 127),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z907 27),Z4111,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1609 u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z303 71),Z3859,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),Z1773,Z2742⟩,⟨⟨(R Z525 u91 91),Z3955,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1312,(R u7 Z1973 7),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z721 71),Z4026,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R u44 Z2227 44),Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3691,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z975 u52 52),Z4129,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1633,Z2586⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),(R Z1822 u52 52),Z2764⟩,⟨⟨(R Z579 u108 108),(R Z3971 u120 120),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1375,Z2017,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z778,(R Z4044 u120 120),Z778,Z778⟩,Z1497,(R u44 Z2243 44),Z3488⟩⟩,⟨⟨⟨Z163,Z3775,Z163,Z163⟩,⟨Z1002,Z4148,Z1002,Z1002⟩,(R u65 Z1673 65),(R u123 Z2629 123)⟩,⟨⟨Z427,Z3917,Z427,Z427⟩,Z1172,Z1881,(R Z2801 u120 120)⟩,⟨⟨(R Z631 u69 69),Z3991,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1391,(R u57 Z2080 57),Z3303⟩,⟨⟨(R u65 Z830 65),Z4077,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R u63 Z2392 63),Z3545⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3817,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1053 u69 69),Z1727,(R Z2695 u120 120)⟩,⟨⟨Z468,Z3933,Z468,Z468⟩,(R u57 Z1223 57),(R u6 Z1920 6),(R u63 Z2821 63)⟩,⟨⟨(R u70 Z676 70),(R Z4007 u120 120),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u91 91),Z2170,Z3335⟩,⟨⟨Z878,Z4094,Z878,Z878⟩,(R u63 (R u27 Z1541 27) 63),(R u44 Z2440 44),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z4116,Z925,Z925⟩,Z1616,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z311 71),Z3864,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1778,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u44 Z531 44),Z3959,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1991 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z729 71),Z4030,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,(R u44 Z2231 44),Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3710,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,(R Z4134 u45 45),Z984,Z984⟩,Z1637,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3903,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),Z1841,Z2768⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3975,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u27 Z1379 27),Z2028,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z787,Z4050,Z787,Z787⟩,Z1505,(R (R Z2326 u110 110) u125 125),Z3498⟩⟩,⟨⟨⟨Z190,Z3783,Z190,Z190⟩,⟨(R Z1025 u5 5),Z4153,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,(R Z2643 u113 113)⟩,⟨⟨Z440,(R Z3921 u45 45),Z440,Z440⟩,Z1184,Z1889,Z2806⟩,⟨⟨(R u6 Z641 6),Z3995,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,Z2122,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z849,(R Z4081 u45 45),Z849,Z849⟩,Z1526,Z2409,Z3551⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3826,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),Z1736,Z2700⟩,⟨⟨Z474,Z3941,Z474,Z474⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1925 6),Z2844⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2181,Z3352⟩,⟨⟨Z886,(R Z4098 u120 120),Z886,Z886⟩,(R u63 Z1549 63),Z2470,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z948 u91 91),Z4120,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1621,Z2548⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,(R u7 Z1113 7),Z1795,Z2755⟩,⟨⟨Z556,Z3963,Z556,Z556⟩,(R u27 Z1333 27),(R u71 Z1999 71),Z3052⟩,⟨⟨Z739,Z4036,Z739,Z739⟩,Z1486,(R u44 Z2235 44),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3743,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,(R Z4138 u45 45),Z992,Z992⟩,(R u1 Z1644 1),Z2607⟩,⟨⟨(R u1 Z386 1),Z3907,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),(R Z1849 u108 108),Z2784⟩,⟨⟨Z613,Z3981,Z613,Z613⟩,(R u27 Z1383 27),Z2042,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u1 Z800 1),(R Z4054 u45 45),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1511,Z2343,Z3509⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3789,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1035,(R Z4158 u120 120),Z1035,Z1035⟩,Z1707,Z2681⟩,⟨⟨Z451,Z3925,Z451,Z451⟩,Z1191,(R Z1900 u69 69),Z2810⟩,⟨⟨(R u6 Z650 6),Z3999,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u44 Z2130 44),Z3318⟩,⟨⟨Z860,Z4085,Z860,Z860⟩,Z1531,Z2415,Z3568⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3830,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),Z1744,Z2713⟩,⟨⟨(R u27 Z490 27),Z3945,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1270,(R u70 Z1944 70),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u7 Z700 7),Z4018,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R u123 Z2213 123),Z3375⟩,⟨⟨Z895,Z4103,Z895,Z895⟩,Z1562,(R (R Z2483 u108 108) u110 110),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z4108,Z902,Z902⟩,(R (R Z1586 u91 91) u127 127),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3841,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1089 70),Z1763,(R Z2726 u61 61)⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,(R Z1293 u58 58),(R u7 Z1965 7),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z714 71),(R Z4023 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u44 Z2224 44),Z3384⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨Z953,Z4126,Z953,Z953⟩,Z1627,Z2579⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3881,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1124 7),(R u44 Z1804 44),Z2760⟩,⟨⟨(R Z576 u108 108),Z3968,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R u27 Z1346 27) u59 59),Z2005,Z3158⟩,⟨⟨Z772,Z4041,Z772,Z772⟩,Z1492,(R u44 Z2240 44),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4144,Z999,Z999⟩,(R u1 Z1656 1),(R Z2620 u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3914,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1163,(R (R Z1876 u5 5) u45 45),Z2796⟩,⟨⟨Z625,Z3988,Z625,Z625⟩,Z1388,(R u57 Z2072 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z811 1),(R Z4059 u120 120),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2382,Z3521⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3806,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,Z1722,Z2689⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,(R Z1214 u120 120),(R u6 Z1914 6),(R u63 Z2815 63)⟩,⟨⟨(R u70 Z667 70),Z4004,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3328⟩,⟨⟨Z873,Z4091,Z873,Z873⟩,(R u63 Z1538 63),Z2435,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z913 27),Z4113,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1610 u64 64),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z308 71),Z3860,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1097 70),Z1774,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z526 u91 91),Z3956,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z723 71),Z4027,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2228 44),Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3696,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z976 u52 52),Z4130,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1634,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z368,Z3900,Z368,Z368⟩,(R u7 Z1130 7),Z1828,Z2765⟩,⟨⟨Z580,(R Z3972 u120 120),Z580,Z580⟩,(R u27 Z1376 27),Z2019,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z781,Z4045,Z781,Z781⟩,Z1499,Z2317,Z3489⟩⟩,⟨⟨⟨Z187,Z3776,Z187,Z187⟩,⟨Z1003,(R Z4149 u120 120),Z1003,Z1003⟩,(R u65 Z1679 65),Z2630⟩,⟨⟨Z431,Z3918,Z431,Z431⟩,Z1176,Z1883,(R Z2802 u120 120)⟩,⟨⟨Z633,Z3992,Z633,Z633⟩,Z1392,(R Z2086 u45 45),Z3306⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4078,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,(R u63 Z2399 63),Z3546⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3823,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,Z1730,(R Z2696 u120 120)⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,(R u57 Z1225 57),(R u6 Z1921 6),(R u63 Z2823 63)⟩,⟨⟨(R Z682 u110 110),(R Z4008 u120 120),(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1424 u91 91),(R u44 Z2171 44),Z3339⟩,⟨⟨Z880,Z4095,Z880,Z880⟩,(R u63 Z1543 63),(R u44 Z2442 44),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4117,Z928,Z928⟩,Z1618,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z312 71),Z3866,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1780,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u44 Z537 44),Z3960,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1321 u122 122),(R u71 Z1993 71),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,(R u44 Z2232 44),Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3716,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z988,(R Z4135 u45 45),Z988,Z988⟩,Z1638,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3904,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1146 71),(R Z1846 u108 108),Z2770⟩,⟨⟨Z609,Z3976,Z609,Z609⟩,(R u27 Z1380 27),Z2033,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z792,Z4051,Z792,Z792⟩,Z1508,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3500⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3784,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),(R Z4154 u120 120),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1699,Z2675⟩,⟨⟨Z443,(R Z3922 u45 45),Z443,Z443⟩,Z1186,Z1890,Z2807⟩,⟨⟨(R u6 Z642 6),Z3996,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1412,Z2124,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z854,Z4082,Z854,Z854⟩,Z1528,Z2410,Z3563⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3827,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1067 6),Z1741,Z2701⟩,⟨⟨(R u27 Z477 27),Z3942,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1935 70),Z2845⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,Z2183,Z3353⟩,⟨⟨Z889,Z4099,Z889,Z889⟩,(R u63 Z1550 63),Z2471,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z949 u91 91),Z4121,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1622,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3875,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),Z1796,Z2756⟩,⟨⟨Z558,Z3964,Z558,Z558⟩,(R u27 Z1336 27),(R u71 Z2000 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1487,(R u44 Z2236 44),Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z993,Z4140,Z993,Z993⟩,(R u1 Z1647 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z391,Z3908,Z391,Z391⟩,(R u71 Z1153 71),(R Z1850 u108 108),Z2785⟩,⟨⟨Z616,Z3982,Z616,Z616⟩,(R u27 Z1384 27),Z2048,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z802 1),Z4055,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2345,Z3512⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3792,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1710,Z2682⟩,⟨⟨Z453,Z3926,Z453,Z453⟩,Z1194,(R Z1901 u69 69),(R u63 Z2811 63)⟩,⟨⟨(R u6 Z651 6),Z4000,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R Z2142 u58 58),Z3319⟩,⟨⟨Z863,(R Z4086 u120 120),Z863,Z863⟩,Z1532,Z2419,Z3570⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3833,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1074 6),Z1745,(R Z2721 u61 61)⟩,⟨⟨(R u27 Z493 27),Z3946,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1280,(R u70 Z1947 70),Z2862⟩,⟨⟨(R u7 Z701 7),Z4019,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),Z2214,Z3376⟩,⟨⟨Z896,(R Z4104 u45 45),Z896,Z896⟩,Z1563,(R (R Z2484 u108 108) u110 110),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3623,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z903 27),(R Z4109 u120 120),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1587,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z301 71),Z3854,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1091 70),Z1768,Z2729⟩,⟨⟨(R Z521 u91 91),Z3953,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1294 u58 58),(R u7 Z1967 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4024,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2225 44),Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3689,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z956,Z4127,Z956,Z956⟩,Z1628,Z2580⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1126 7),(R u44 Z1810 44),Z2761⟩,⟨⟨(R Z577 u108 108),Z3969,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R u27 Z1347 27) u59 59),Z2011,Z3178⟩,⟨⟨Z775,Z4042,Z775,Z775⟩,Z1494,(R u44 Z2241 44),Z3470⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨Z1000,Z4145,Z1000,Z1000⟩,Z1661,(R u123 Z2625 123)⟩,⟨⟨Z421,Z3915,Z421,Z421⟩,Z1168,Z1879,Z2797⟩,⟨⟨(R Z627 u69 69),Z3989,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R u57 Z2074 57),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨(R u65 Z821 65),Z4060,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R u63 Z2388 63),Z3522⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3811,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1048,Z1724,Z2693⟩,⟨⟨Z463,(R Z3931 u120 120),Z463,Z463⟩,(R Z1215 u120 120),(R u6 Z1915 6),(R u63 Z2817 63)⟩,⟨⟨(R u70 Z670 70),Z4005,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3331⟩,⟨⟨Z875,Z4092,Z875,Z875⟩,(R u27 Z1539 27),(R u44 Z2436 44),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3639,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z916 27),(R Z4114 u45 45),(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1612 u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z309 71),Z3861,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1099 70),Z1775,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z527,Z3957,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1978 7),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z726 71),(R Z4028 u120 120),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2229 44),Z3403⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3697,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z977 u52 52),(R Z4132 u45 45),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1635,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3901,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1831,Z2766⟩,⟨⟨Z586,Z3973,Z586,Z586⟩,(R u27 Z1377 27),Z2023,Z3199⟩,⟨⟨Z784,Z4046,Z784,Z784⟩,Z1500,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3491⟩⟩,⟨⟨⟨Z188,Z3778,Z188,Z188⟩,⟨Z1004,Z4150,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),(R u123 Z2638 123)⟩,⟨⟨Z433,Z3919,Z433,Z433⟩,Z1178,Z1884,(R Z2803 u120 120)⟩,⟨⟨(R u6 Z635 6),Z3993,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2117,Z3309⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,Z1523,(R u63 Z2401 63),Z3547⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3824,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),Z1731,(R Z2698 u120 120)⟩,⟨⟨Z472,Z3935,Z472,Z472⟩,(R u57 Z1226 57),(R u6 Z1923 6),(R u63 Z2824 63)⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R Z1425 u91 91),(R u44 Z2175 44),Z3341⟩,⟨⟨Z882,Z4096,Z882,Z882⟩,(R u63 Z1544 63),Z2444,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z4118,Z931,Z931⟩,Z1619,Z2511⟩,⟨⟨(R u71 Z313 71),Z3868,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,Z1789,Z2753⟩,⟨⟨Z554,(R Z3961 u45 45),Z554,Z554⟩,(R u27 Z1327 27),(R u71 Z1994 71),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,(R u44 Z2233 44),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R (R Z4136 u45 45) u120 120),Z989,Z989⟩,Z1639,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3905,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R Z1847 u108 108),Z2771⟩,⟨⟨Z610,Z3979,Z610,Z610⟩,(R u27 Z1381 27),Z2038,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4052,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,(R (R Z2328 u105 105) u125 125),Z3501⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3786,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,Z1701,Z2676⟩,⟨⟨Z448,Z3923,Z448,Z448⟩,Z1187,Z1892,(R u63 Z2808 63)⟩,⟨⟨(R u6 Z644 6),(R Z3997 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,Z2126,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z856,Z4083,Z856,Z856⟩,Z1529,Z2412,Z3564⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3828,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),Z1742,Z2704⟩,⟨⟨(R u27 Z480 27),Z3943,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1234 57),(R u70 Z1938 70),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u7 Z695 7),Z4015,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1439,Z2188,Z3372⟩,⟨⟨Z892,Z4100,Z892,Z892⟩,(R u63 (R u27 Z1552 27) 63),Z2481,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z950 u91 91),(R Z4123 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1623,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3876,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),Z1798,Z2757⟩,⟨⟨Z564,Z3965,Z564,Z564⟩,(R u27 Z1339 27),(R u71 Z2002 71),(R u123 Z3083 123)⟩,⟨⟨Z761,Z4038,Z761,Z761⟩,Z1488,(R u44 Z2237 44),Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3749,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4141,Z995,Z995⟩,(R u1 Z1649 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3911,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R Z1851 u108 108),Z2786⟩,⟨⟨Z618,Z3983,Z618,Z618⟩,(R u27 Z1385 27),(R Z2060 u120 120),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z804 1),Z4056,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2346,Z3515⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3801,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,Z4160,Z1039,Z1039⟩,Z1715,Z2683⟩,⟨⟨Z454,Z3927,Z454,Z454⟩,Z1200,(R Z1902 u69 69),Z2812⟩,⟨⟨(R u6 Z653 6),Z4001,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3320⟩,⟨⟨Z866,Z4087,Z866,Z866⟩,Z1533,Z2421,Z3572⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3835,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),Z1746,(R Z2722 u61 61)⟩,⟨⟨Z496,Z3947,Z496,Z496⟩,Z1283,(R u70 Z1950 70),Z2863⟩,⟨⟨(R u7 Z703 7),Z4020,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R u123 Z2215 123),Z3378⟩,⟨⟨Z897,Z4105,Z897,Z897⟩,(R (R Z1582 u91 91) u127 127),(R Z2485 u110 110),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473393 ok2473393)
