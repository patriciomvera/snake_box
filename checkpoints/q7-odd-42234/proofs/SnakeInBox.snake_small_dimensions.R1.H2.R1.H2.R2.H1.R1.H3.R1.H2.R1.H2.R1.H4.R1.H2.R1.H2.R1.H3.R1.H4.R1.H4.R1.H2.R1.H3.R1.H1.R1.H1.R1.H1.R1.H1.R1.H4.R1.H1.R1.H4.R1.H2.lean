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
private def s2458667 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3309873) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 125357211287616) (lf 99517413531813) (lf 99517413531813)) (lf 516155) (lf 1153045214564843680)) (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 8412670170696942895236) (lf 61030211084387)) (node (node (lf 711652314142883974) (lf 15301640197) (lf 711652314142883974) (lf 711652314142883974)) (lf 483379) (lf 15906480325) (lf 16040927441)) (node (node (lf 6375858207) (lf 15302008932) (lf 6375858207) (lf 6375858207)) (lf 1116998273120665752) (lf 122609976533143) (lf 3219847))) (node (node (node (lf 73733) (lf 3277117) (lf 73733) (lf 73733)) (node (lf 6912598055) (lf 123159530176596) (lf 6912598055) (lf 6912598055)) (lf 11806208974138999439392) (lf 1603336999258325028)) (node (node (lf 1319057) (lf 3391859) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 118211393151171) (lf 130857655943338)) (node (node (lf 720660063086346376) (lf 11275395112) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366442524836) (lf 14966972615) (lf 1071986469257216176)) (node (node (lf 53330676293661) (lf 14630977560) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 5704851481) (lf 3195149))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 15705260138) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595480224) (lf 1612349146651181094)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 936859236700815496) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 15033491552) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 8265082710607389065360) (lf 140754200363192)) (node (node (lf 8265006124671624741008) (lf 126455112319016) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 95509714830349899919622172) (lf 68725718556701) (lf 3277077))) (node (node (node (lf 1417361) (lf 3277151) (lf 1417361) (lf 1417361)) (node (lf 58827026554915) (lf 138554169589866) (lf 58827026554915) (lf 58827026554915)) (lf 55530505183301) (lf 15638257865)) (node (node (lf 117110136316053) (lf 12080021509) (lf 117110136316053) (lf 117110136316053)) (lf 11215841098488869093392) (lf 129207314768067) (lf 7449960495)) (node (node (lf 10537361557) (lf 12080783412) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 5704818709) (lf 7382745150)) (node (node (lf 29139809902627) (lf 105565599039546) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 1008928926708908190) (lf 3162407)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 138551351017536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516127) (lf 6778806339)) (node (node (lf 1433735) (lf 3539307) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 56629748359235) (lf 13355938164705535475786)) (node (node (lf 18143619768341) (lf 15704342533) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 7449747535) (lf 17248919785)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 8120885333) (lf 3293443))) (node (node (node (lf 1122437) (lf 3440961) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 136353669906516) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 130307766132901)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 8486466157489772093574) (lf 59930565189677)) (node (node (lf 828750302635262088) (lf 12483354682) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163456660) (lf 1712209) (lf 811091)) (node (node (lf 106113677910173) (lf 128653061865496) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 8120967193) (lf 3326221))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 126458870415456) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 16040927463)) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 1044949476249731208) (lf 15906676941)) (node (node (lf 981871590655615122) (lf 15436144742) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120705081) (lf 5839151171) (lf 208915598770236)) (node (node (lf 3422855203) (lf 102266661453876) (lf 3422855203) (lf 3422855203)) (lf 139101174472891) (lf 6510338127) (lf 3162395))) (node (node (node (lf 1417373) (lf 3490145) (lf 1417373) (lf 1417373)) (lf 10994736874783114616866) (lf 112713432342723) (lf 16712016101)) (node (node (lf 7822230220957683957892) (lf 12885426181) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783081) (lf 5167996997) (lf 16040943847)) (node (node (lf 12684861589) (lf 12886089792) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 14295793812) (lf 141304224751809)) (node (node (lf 55528357437477) (lf 14631256122) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 6510338141) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 123158724870216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015844126878) (lf 6913024035)) (node (node (lf 1695919) (lf 3342701) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 56630687948871) (lf 13355938164155175485482)) (node (node (lf 2214797333) (lf 16912449541) (lf 2214797333) (lf 2214797333)) (lf 33538661720085) (lf 7449862223) (lf 17248919729)) (node (node (lf 12819095703) (lf 16912621692) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 6510272537) (lf 3449251))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 125358687682646) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115557105825) (lf 129757943210148)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 12101424440460528091144) (lf 68726792429613)) (node (node (lf 1270031589472165906) (lf 13422878792) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1396149973103820838) (lf 14027448525) (lf 2040039)) (node (node (lf 123708011454623) (lf 102265856147496) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 14899962010) (lf 3260687))) (node (node (node (lf 237585) (lf 3195219) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 126459138850916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 1106053) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 120410416455883) (lf 139104127590605)) (node (node (lf 4093878299) (lf 16644104312) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 6241820755) (lf 17181941948)) (node (node (lf 3422904355) (lf 117659824472116) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 12913153249393488019486) (lf 3178785))) (node (node (node (lf 253969) (lf 3424613) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 125907840311491) (lf 136904835899561)) (node (node (lf 5838675991) (lf 14227767301) (lf 5838675991) (lf 5838675991)) (lf 11879686313) (lf 6241755205) (lf 16040911023)) (node (node (lf 2214846487) (lf 14228267092) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 14295793812) (lf 17249018081)) (node (node (lf 88255274378863047984037892) (lf 128655343566906) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592315) (lf 12986944728738600452128) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 136352864600136) (lf 3154452519) (lf 3154452519)) (lf 11806208975238779568176) (lf 55531981545509)) (node (node (lf 270353) (lf 3309935) (lf 270353) (lf 270353)) (lf 7315365933) (lf 127007083520195) (lf 130857723322538)) (node (node (lf 88520954912905) (lf 1187975) (lf 88520954912905) (lf 88520954912905)) (lf 11363464594523139899412) (lf 16040730831) (lf 15638077617)) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 6510256201) (lf 3178761))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 10920724719606218145828) (lf 138552827412566) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197630113) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 128106595147913) (lf 16980484331)) (node (node (lf 102814874558611) (lf 14362402902) (lf 102814874558611) (lf 102814874558611)) (lf 1396149972701069334) (lf 123709085556937) (lf 2039929)) (node (node (lf 123708011454617) (lf 117659019165736) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 68725987057749) (lf 3522835))) (node (node (node (lf 630813) (lf 3391829) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 128658296356966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 136904835916005)) (node (node (lf 117108525670547) (lf 10200743941) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 129207314784459) (lf 7449960551)) (node (node (lf 4093878293) (lf 10201735192) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 51132995624981) (lf 7449862207)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 385031) (lf 3408231) (lf 385031) (lf 385031)) (lf 129204361715875) (lf 125908377215173) (lf 15638012073)) (node (node (lf 87421443301523) (lf 1785861) (lf 87421443301523) (lf 87421443301523)) (lf 434227) (lf 13758980293) (lf 16040960233)) (node (node (lf 4228112411) (lf 1786001) (lf 4228112411) (lf 4228112411)) (lf 864792845361676440) (lf 52232641470535) (lf 1157563659344150720)) (node (node (lf 125905424130211) (lf 116561118134336) (lf 125905424130211) (lf 125905424130211)) (lf 4362592287) (lf 140752589668560) (lf 3309867))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 126456722931776) (lf 125905692598437) (lf 125905692598437)) (lf 4228341807) (lf 140752589553824)) (node (node (lf 1433745) (lf 3391851) (lf 1433745) (lf 1433745)) (lf 1053944578930204834) (lf 8412670172895966150788) (lf 61030211084331)) (node (node (lf 963853893275631750) (lf 15301910628) (lf 963853893275631750) (lf 963853893275631750)) (lf 417827) (lf 1062963875027697860) (lf 16040927409)) (node (node (lf 10805829787) (lf 15435874321) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 122060220711062) (lf 3227907))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 125358553464916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421857) (lf 13134568224772871192612)) (node (node (lf 1450129) (lf 3424627) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 828750302635278484) (lf 12080021511) (lf 828750302635278484) (lf 828750302635278484)) (lf 103366442524820) (lf 16040714439) (lf 1153052362329948336)) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026805) (lf 8120868889) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 16644784248) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933327044768) (lf 1612345298024710182)) (node (node (lf 29138736029715) (lf 3441021) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 8560226109437932765320) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 15301640199) (lf 120409073901723) (lf 120409073901723)) (lf 8120639541) (lf 5839167571) (lf 2072701)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 12839366271999003951132) (lf 3211543))) (node (node (node (lf 1679505) (lf 3318163) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (lf 55531042054213) (lf 15638257833)) (node (node (lf 117110136348821) (lf 12080685108) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681342992) (lf 981897982156300482) (lf 7449927759)) (node (node (lf 12684861595) (lf 12482723857) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 51132995510293) (lf 7382745150)) (node (node (lf 55528088969251) (lf 109963645616186) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 1008928926440472734) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 6778806307)) (node (node (lf 1695879) (lf 3178861) (lf 1695879) (lf 1695879)) (lf 4094009387) (lf 56630151028807) (lf 13355938164705535475754)) (node (node (lf 1677910037) (lf 15704563818) (lf 1677910037) (lf 1677910037)) (lf 1482805) (lf 6375989323) (lf 15906709713)) (node (node (lf 10671579287) (lf 16643981329) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 5839167513) (lf 3326211))) (node (node (node (lf 1220741) (lf 3522881) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 138552693194836) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744817) (lf 128108474179749)) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 8486466157489704943750) (lf 68726792478797)) (node (node (lf 1269787) (lf 12885426183) (lf 1269787) (lf 1269787)) (lf 4228325415) (lf 12396576851988690042896) (lf 811059)) (node (node (lf 123705863954589) (lf 136349643374616) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 8120770585) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 128657893703776) (lf 128105521160357) (lf 128105521160357)) (lf 5570601027) (lf 15638257863)) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 1663051) (lf 15906676909)) (node (node (lf 1286173) (lf 15704342535) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 5839151123) (lf 208915598639164)) (node (node (lf 6644080675) (lf 105565196386356) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 6510338079) (lf 3195163))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (lf 10994736881380318609451) (lf 117111478853827) (lf 15638241481)) (node (node (lf 1237015) (lf 12885991488) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 6241755211) (lf 16040943823)) (node (node (lf 846764701413228692) (lf 13422362641) (lf 846764701413228692) (lf 846764701413228692)) (lf 101716973658265) (lf 1745044) (lf 17249050849)) (node (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 53332690051105) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 7181459523)) (node (node (lf 927837191354318982) (lf 3162479) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 98530627489893313900199942) (lf 130307900137643)) (node (node (lf 88520954929301) (lf 16912523388) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782372) (lf 14027448523) (lf 15906513073)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 8120885321) (lf 3482023))) (node (node (node (lf 73735) (lf 3195205) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 126458199326806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197728433) (lf 1062977070777794724)) (node (node (lf 5570224147) (lf 3473785) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 114912455614661) (lf 13429720636300764741676)) (node (node (lf 1270046982769180699) (lf 14227767303) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1396149973103820822) (lf 123709085573321) (lf 2040023)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 122060489179290) (lf 3293455))) (node (node (node (lf 368657) (lf 3227987) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 128658162139236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 15503777959)) (node (node (lf 99516071190675) (lf 1187845) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 129206509478091) (lf 139104127590573)) (node (node (lf 6241361947) (lf 16912449543) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 5704933445) (lf 140754468831420)) (node (node (lf 6644129827) (lf 14631206964) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 123710025195735) (lf 3211553))) (node (node (node (lf 385041) (lf 3457381) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 125908377182403) (lf 128108474212521)) (node (node (lf 5838659603) (lf 14228168788) (lf 5838659603) (lf 5838659603)) (lf 12953460909) (lf 7315497029) (lf 131407411994831)) (node (node (lf 4228128799) (lf 14362001425) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 1761367) (lf 17249018049)) (node (node (lf 88255274414894044026257412) (lf 136351925076026) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356244511) (lf 141302345490641) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 138551887888456) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779568160) (lf 59930162274341)) (node (node (lf 401425) (lf 3342703) (lf 401425) (lf 401425)) (lf 11879686315) (lf 118211393167559) (lf 1071986469458493610)) (node (node (lf 101715094446217) (lf 10200743943) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608667668) (lf 13893198023) (lf 17248690353)) (node (node (lf 35736342749209) (lf 109961363914776) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 8120967253) (lf 3211529))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 10920724715757726105608) (lf 15034171488) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7121298999747529801888) (lf 1892455)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 128107132035269) (lf 15906726093)) (node (node (lf 120407060603027) (lf 1785863) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 14027432137) (lf 25233924152)) (node (node (lf 7084274890716363292816) (lf 14631108648) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 68725987057741) (lf 3178773))) (node (node (node (lf 630829) (lf 3277149) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 136354877866086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 128108608659657)) (node (node (lf 117110136283283) (lf 10201636888) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 120410416439491) (lf 61030076833871)) (node (node (lf 6241361941) (lf 11274616849) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 46734814781461) (lf 901214)) (node (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 123710025162911) (lf 3195173))) (node (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 125908377247941) (lf 136904835670185)) (node (node (lf 118207768879251) (lf 1785989) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 15906480331) (lf 17248936173)) (node (node (lf 6375596059) (lf 15033171985) (lf 6375596059) (lf 6375596059)) (lf 1116998273120764072) (lf 52232641470487) (lf 3162371)) (node (node (lf 99517413499043) (lf 117660629778496) (lf 99517413499043) (lf 99517413499043)) (lf 532543) (lf 123709957996704) (lf 3178801))))) (node (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 128655746220096) (lf 125906229469349) (lf 125906229469349)) (lf 4228341791) (lf 6913040483)) (node (node (lf 1695889) (lf 3441003) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 8412670172896167501956) (lf 59930565173291)) (node (node (lf 963857191810515078) (lf 15435874309) (lf 963857191810515078) (lf 963857191810515078)) (lf 417811) (lf 1695823) (lf 17248936145)) (node (node (lf 10805829783) (lf 15436226662) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 6510272597) (lf 3260675))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 126458065109076) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 1603340847750348836)) (node (node (lf 1712273) (lf 3473779) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 8486430125394151096454) (lf 68726792478821)) (node (node (lf 828746454143238280) (lf 12080701492) (lf 828746454143238280) (lf 828746454143238280)) (lf 101167217803412) (lf 16040845519) (lf 1153052362061512880)) (node (node (lf 87045020344130017658339344) (lf 125354526933016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311931) (lf 8120967241) (lf 3260685))) (node (node (node (lf 79790579942186610048679940) (lf 3260747) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 16913219708) (lf 128104447402149) (lf 128104447402149)) (lf 9445602263833815416992) (lf 1612349146650951718)) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (lf 11879702699) (lf 1044945627757707400) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 15301927012) (lf 120409073868947) (lf 120409073868947)) (lf 4362543145) (lf 5704933443) (lf 68726792364093)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 1826911) (lf 3227927))) (node (node (node (lf 1286277) (lf 3342687) (lf 1286277) (lf 1286277)) (lf 58827831861283) (lf 55531042086981) (lf 136904835915977)) (node (node (lf 6641530511650192507012) (lf 12482723845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 1053955576194228418) (lf 7449927727)) (node (node (lf 10805813397) (lf 12483436602) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 12544200348022960848916) (lf 17249050873)) (node (node (lf 55528894275619) (lf 116560715481146) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 1004422578034032798) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 117661166649416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 7181492323)) (node (node (lf 1433759) (lf 3195245) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 56630687899719) (lf 13355938164705535279146)) (node (node (lf 1677910025) (lf 16643981317) (lf 1677910025) (lf 1677910025)) (lf 33538661834789) (lf 6375989319) (lf 15906709681)) (node (node (lf 12819095707) (lf 16644186232) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 6510272585) (lf 3350935))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 14631485526) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744801) (lf 130307497435301)) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 1646665) (lf 68726792478765)) (node (node (lf 32437673631771) (lf 12886007872) (lf 32437673631771) (lf 32437673631771)) (lf 4228276263) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 122610245001371) (lf 3211535))) (node (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 136354475212896) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 15638257831)) (node (node (lf 46732801187861) (lf 1105925) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 1486230763086635074) (lf 16980484301)) (node (node (lf 2214830107) (lf 15704580202) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 12470386349580669698066) (lf 17181941996)) (node (node (lf 2886000675) (lf 109963242962996) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 6376054863) (lf 3244315))) (node (node (node (lf 1679533) (lf 3375461) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 125907571876035) (lf 15638241449)) (node (node (lf 1677910035) (lf 13422362629) (lf 1677910035) (lf 1677910035)) (lf 12953460911) (lf 7315497035) (lf 16040943791)) (node (node (lf 1302559) (lf 13422960712) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 14295793812) (lf 17249050817)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 6510338081) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 126457259802696) (lf 2751782947) (lf 2751782947)) (lf 35738356260913) (lf 1876069)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 84122774184073) (lf 1187847) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608782356) (lf 14027448519) (lf 17248886993)) (node (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 5839069209) (lf 3547567))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 128657222615126) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 127558718357668)) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 128106595147973) (lf 13429788191944845393964)) (node (node (lf 102815008792731) (lf 14228185172) (lf 102815008792731) (lf 102815008792731)) (lf 1396146674166186006) (lf 14027448521) (lf 1892567)) (node (node (lf 123705863938201) (lf 109962437656616) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311925) (lf 14698496154) (lf 3326223))) (node (node (node (lf 630801) (lf 3277139) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 136354743648356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 1071984270166769830)) (node (node (lf 117108257235091) (lf 1089553) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 120410282221763) (lf 9298226494919463764140)) (node (node (lf 2214830101) (lf 16912539772) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 5704933397) (lf 16980476092)) (node (node (lf 87650737709102135901454371) (lf 123157382692916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 123710025195727) (lf 3277089))) (node (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 117111747322053) (lf 16712016073)) (node (node (lf 5838725143) (lf 14362001413) (lf 5838725143) (lf 5838725143)) (lf 12953460905) (lf 7315628109) (lf 131407411994799)) (node (node (lf 6375612447) (lf 14362484822) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 6376054867) (lf 141303956119745)) (node (node (lf 95119098552483) (lf 138550948364346) (lf 95119098552483) (lf 95119098552483)) (lf 4362592315) (lf 123710025113761) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3522875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912548903) (lf 117661971955796) (lf 6912548903) (lf 6912548903)) (lf 11806208975238779502624) (lf 1603340847750594628)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (lf 11611234469) (lf 127007486189767) (lf 1071986469458493610)) (node (node (lf 101715631349897) (lf 10201653272) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447573) (lf 14966972619) (lf 1153052362330144976)) (node (node (lf 53330676293663) (lf 116558433779736) (lf 53330676293663) (lf 53330676293663)) (lf 103366643761306) (lf 6510256153) (lf 3227913))) (node (node (node (lf 1237127) (lf 3424585) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145800) (lf 15302606948) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9445602264933595545776) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 128106595131529) (lf 15906726061)) (node (node (lf 120409073885339) (lf 1785991) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 15101206733) (lf 17249018089)) (node (node (lf 8264866511433774596240) (lf 123156577386536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810909) (lf 68725987057693) (lf 3195157))) (node (node (node (lf 9887797121271134814212) (lf 3342685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 128108608659625)) (node (node (lf 99516339658901) (lf 11274616837) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 129206509461699) (lf 61030076833839)) (node (node (lf 6241624093) (lf 11275477032) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 6241820741) (lf 901182)) (node (node (lf 93469629776035) (lf 136351522422836) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 122610245099727) (lf 3227941))) (node (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 7822338331541218279556) (lf 9150634525732254580904)) (node (node (lf 118208171548823) (lf 15033171973) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 14027432133) (lf 16040960209)) (node (node (lf 4228112407) (lf 15033573472) (lf 4228112407) (lf 4228112407)) (lf 1116998273120764056) (lf 52232641372183) (lf 3187075)) (node (node (lf 125905692565667) (lf 14631305280) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 140752589668512) (lf 3211569))))) (node (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (lf 516143) (lf 7181475939)) (node (node (lf 1302663) (lf 3457387) (lf 1302663) (lf 1302663)) (lf 3288703019) (lf 1630279) (lf 61030076801067)) (node (node (lf 1253401) (lf 15436128358) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 6376005711) (lf 16040730801)) (node (node (lf 12819112095) (lf 15704342545) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 5839167561) (lf 3285391))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 128657088397396) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 130307766132933)) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 8486466154191170060422) (lf 59930565189709)) (node (node (lf 828750302635278472) (lf 12482723847) (lf 828750302635278472) (lf 828750302635278472)) (lf 103366241058964) (lf 8781650092566125297862) (lf 1153051262549885104)) (node (node (lf 87046200935750735069642768) (lf 126454038577176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504365) (lf 6510157849) (lf 3293453))) (node (node (node (lf 79791760533807327459983364) (lf 3293515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 125359358771296) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 13208364209366475784230)) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 1044949476249747592) (lf 16980484325)) (node (node (lf 837756402579759250) (lf 15435874311) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543129) (lf 5704933395) (lf 208915598770268)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 6510338135) (lf 3277079))) (node (node (node (lf 1417349) (lf 3408225) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 97926090784102505085681668) (lf 128108608430249)) (node (node (lf 7822122132367603810436) (lf 12483338298) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702701) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 12684894365) (lf 12885426193) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 1745092) (lf 141304224751841)) (node (node (lf 29140078370853) (lf 117660227125306) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 1843297) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 14631370824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105565935485086) (lf 6913024067)) (node (node (lf 1695903) (lf 3309933) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 56630687883331) (lf 13355929156955920744490)) (node (node (lf 18143619751945) (lf 16644087928) (lf 18143619751945) (lf 18143619751945)) (lf 33538930286629) (lf 7449731143) (lf 17248919761)) (node (node (lf 14966579355) (lf 16912449553) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 8120967255) (lf 3416479))) (node (node (node (lf 1613957) (lf 3457347) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 123159664394326) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197728441) (lf 129757943210180)) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 40136939708425) (lf 68726792429645)) (node (node (lf 10404224882845128286226) (lf 13422362631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 114912858317001) (lf 203416228479026)) (node (node (lf 123705863954585) (lf 98967321215016) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 14899962058) (lf 3244303))) (node (node (node (lf 7379454313395251101828) (lf 3162451) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 138553498501216) (lf 128105521225897) (lf 128105521225897)) (lf 97322144410151951708749891) (lf 128108608413863)) (node (node (lf 83418980732527781374738436) (lf 1089543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 1486246156383649867) (lf 16980484269)) (node (node (lf 1946378261) (lf 16643981319) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 1744981) (lf 140754468831420)) (node (node (lf 3422871587) (lf 116560312827956) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 6376054815) (lf 3277083))) (node (node (node (lf 918828892453732484) (lf 3391845) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361732267) (lf 117111747289283) (lf 136904835899593)) (node (node (lf 2080579607) (lf 13422862408) (lf 2080579607) (lf 2080579607)) (lf 106114751766697) (lf 7315529805) (lf 16040911055)) (node (node (lf 2214846491) (lf 14227767313) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 14295793812) (lf 141304224555201)) (node (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 6510321697) (lf 3522857)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 128656283091016) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 59930162520101)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (lf 7315234853) (lf 118210990497987) (lf 130857723322570)) (node (node (lf 88520954929289) (lf 1105937) (lf 88520954929289) (lf 88520954929289)) (lf 11363446580124630417428) (lf 14966989007) (lf 17248886961)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637226) (lf 8120885273) (lf 3383707))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 136353804124246) (lf 26940786663461) (lf 26940786663461)) (lf 141300197695665) (lf 129757741613220)) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 110514274869385) (lf 15906726117)) (node (node (lf 120407194837147) (lf 14362001415) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103722518) (lf 15101206735) (lf 16644882646)) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 122060489179290) (lf 3391763))) (node (node (node (lf 368669) (lf 3342675) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 138553766936676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 15638257893)) (node (node (lf 99516339626131) (lf 1187973) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 129206375243971) (lf 1957999)) (node (node (lf 6241394717) (lf 10200743953) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 51132995625029) (lf 140754468831420)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 123710025195679) (lf 3359011))) (node (node (node (lf 253959) (lf 3359079) (lf 253959) (lf 253959)) (lf 102816082649251) (lf 125907840344261) (lf 16712016041)) (node (node (lf 84023517438318590189256710) (lf 14362386518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 14027432139) (lf 1076488969238724782)) (node (node (lf 2080595991) (lf 1785873) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 6376054807) (lf 17248821441)) (node (node (lf 99517145063587) (lf 109964048269376) (lf 99517145063587) (lf 99517145063587)) (lf 4362592303) (lf 141302345490593) (lf 3260715)))) (node (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (node (lf 6912532515) (lf 14631469140) (lf 6912532515) (lf 6912532515)) (lf 11806208975238511067168) (lf 1603340847750594596)) (node (node (lf 1187977) (lf 3359091) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 127008023060679) (lf 129758144315562)) (node (node (lf 6789122479188201341064) (lf 11274616839) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 16040714443) (lf 1153052362330144944)) (node (node (lf 35736342732825) (lf 117657945423896) (lf 35736342732825) (lf 35736342732825)) (lf 104466155389082) (lf 8120868937) (lf 3178765))) (node (node (node (lf 1368199) (lf 3457353) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218129416) (lf 15436824678) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602264933595545760) (lf 1612349146651181126)) (node (node (lf 84672462880915) (lf 3391869) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 1044949476249747652) (lf 139104127639781)) (node (node (lf 102815008776339) (lf 15033171975) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 15101206729) (lf 16712016057)) (node (node (lf 8265006124671624773776) (lf 125355600674856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95507501207548606221221916) (lf 68725718556749) (lf 3227925))) (node (node (node (lf 1286289) (lf 3211615) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 136355146301546) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 16712016103)) (node (node (lf 117108525703317) (lf 11275378728) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 129207314800843) (lf 7449960527)) (node (node (lf 10805813403) (lf 12080021521) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 6241820693) (lf 770110)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 122610245099679) (lf 3309861))) (node (node (node (lf 9961593105864873607174) (lf 3539303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 8412634141899923931268) (lf 1925227)) (node (node (lf 118208171532435) (lf 15033475168) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 15906513101) (lf 17248936169)) (node (node (lf 6375596055) (lf 15301640209) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 14967038151) (lf 3195139)) (node (node (lf 125906229436579) (lf 123158187999296) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 1153045214564843680) (lf 3260721))))))
set_option maxRecDepth 524288 in
private def p2458667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcca40ac82d1029303e36b8698981b0dc421d4c0b8202302605e8398980f029404f8919010a131c264846b0955301605280a30dae1b6439186b913112f3e05280a30dae1c8c5e786b9130a1b644c44bb5814602845da4c038eee1dc44b483491319300636b875c97ff19bc56e4bd187de0fd45e84bfd87ea1d725fdc48d165d1ebe3d7807e90d7195c317486990d621a25fcc56d08b21872561cac30d152fde060856c97eb166c4b84bf38d4618c25f8c95901c20d9c0944bef87561d2a5f6c3550e752fae2c9896c95bb029404f8adc97d3165c4ac4be7959e22f25f2c8c910160c4a5f1c3ef074210ea5f0c0a1013e0cec1a1834f12c22564070812897bf16a44ac48af915e1cea5eec74b16232c444614bdb8fde08fa433cafb10cd2f6617c83129783121c5e04bd781822e825eac37b01c20e025e9c1eb15952f2e33a8bca97a30e644b24bcf814a028c3b2865f0e492f36351861c979716644b64665814a027c24f8665098d2f260658316978f08743204bc5843a1cbc3208af795ee2282408c8b1102121ee458887a978707ac1898aed15992f0636b863e977f2ad430f482b8c0e187a3cac79510552ef6436861e97771b6431f479191861e44438861e9773171c3ad4bb786020cca53bca7710e12ed61f7840108820f244b24bb38db219025d8c331046e10625d7c4610c392eb62e285ae975703c45d4c3f106652e9e3518ba58ed61d325d1c76b0ead2e8622c856e973f08743214b9d8c0e1a9c232861c97371a943a44b998eca1d323bfc8bb0efd2a4e549807e972f0be419944ed8d221a2c27684cc972b1b645b34b938746106a5c8c35505f60e8c189479f8f3e017253cc5c50ec522be53c88ae971f118c30e477d85fe1dee3be877a971b0fbc1d0844097170ed43a54b8981960c525c3ca7910e1226603f86e70f66218c44c4841917221021f3c45309f2120a1f2c3e700d20f92367c76d0d9d2cce29e8b3287b70f741ed4b8589fe13f43174b8197022e0e368874c97032bfc3a64b7f836e17f2369c74d0da21b4c5bf46cf8e9a1b3c3668b7f80de0f743a84b7d8a3e144c3924b7b86e206e409347ed8bb217e23c9c7ed0f262de6459873a95e706e45794b778e4e2dd6165871c96e7089412b483f913a20fa3c7c8050f1e2dc6456873a96df1b5c3ad4b6d88f215c25b5c40116552da648486a512012d9e1fd875c96cb0f243a84b638d861d525b0c5c716b92d7e2bb8b5d87f61d7a5adc0e10ad52d66567886c96af17b420f4b55840a19b43184b538c1a2d46246863e969f081433685098d6e18c2283c5070a112d361b28b0a96970d945794b4987860c823dac36505ea10ea3c6c07f0f1a1ed23c3c7b10f0e21842e84b4787560e225a2c72b0c852d0e4828b3712012d0617c8316967f0f3c3aa4b3d8d9201ba3f7c7950fdd2cee371875a8fd722c43f54b3996621d2a59bc027004a2b9a59ac4790c5d2cce3648726963b1b3458e4b3194ee201a597c6050c7d2cb630286429657171c3af4b29963e1fa2593c2d301252c9659088268a1314243ad4b23903e0f02577caef0e752c864608804963f23044374b1d8d9e01ba323c6d90c8d2c6e23a8566963320344658824962f1e4445747c991721f2258ac8ab0e752c4e45788b110512c463c888af0e752c3e3af85110eb92c361d087508f9722ec3e54b0b85ea110a584c3cf07312c1e1d2874a960b1e4c3f64b038e5e200c465889e9603177426f85b695ff1b4c0374afd8b8a1d6a57dc8c1117d1f9e2e2875e8f2f20343cb87e695f32a144014af78f1e21e2572cae50fd91f9e3f3823a95eb08141904af385ea1112578c31710171e5440543db87b601ba577c8ad1182201418b485991822162576c87310112bae56788aa95d3122c31f4ae78c0a1882572c89d11651f9645487e495c70e1c40bc797102d2b8617d8adf804a008c18b4add88f213223c0c07f0f021eb256dc6bf0e9d1e063c087cb02612b662ed860095af1ebc41cc8a910712ace55988048fef225c3fb4ad585f60eac1894ad385f20cfc10e83170c862b464018acf919621da566c4630c412b2e302861e959318d431885010d9601ba560c7351582115428d864b0946024c272853b059213ec3904ac78c0e1a943444ac58c0e1a9453f8689158722f4440c8cb11012b0628f82d701252afe09e814502862afc00e827104ee01bc2688092957f04f40a184d509b601bc1368092957b181c3484abb89f60a840374ab98a3e16ba55bc4fb0e992ad64378ab3918222b2558c73b14992abe1988641155b204c555c89d10f92aa610f822114fb29f40044aa783be18da552c0c1062d2a8e1cc81950b612a860a285b0953f10341cc48738f2621ca54ec0f106652a6e10e833095331a5c29285ae952f1e3c4028314952b1a6435082ad09f601ba549c7ad152301743c087a08ef71dec0044a8f89c21a7a546c0cd1517002402e877b11721e7a544c331150f22ac542c8cb10191b1623785668d871b14361806e95070f0c1cc4a8188021d7253fc3b50e9129f603f877f11761eb253dc7ad00fd29e63a38a778f22230a53ac4530d2d29ce070856c94e329c451785a5141929c62c78593142129be1a18349139529b6518858f148d299e5338a6b94d628742c78a2094d7166c534c589145d299e5148a370b0a2932532c02b017605840a3808100dd) (ReplayFast.packedGroup 6 0x21f60c783988d3714f42ff44378d761af40374433886e28a42198a0b191e1a6a402c275072d1a6e4508437145210cc49a897111e6327451082f5087a110c1d083c307920f1c1e281b9139e28ac037804d05f20d0c39d853d115a22cc460889d117e201443e874906261a6c35181df0cda198c39182511446289436b82130c2e19023d5c7ab00fd327e1508280993b10dc51484331937169450548a1886e28a42198a0b0eee228264cc5bd077a1d2a64bc7490e8e0ef41dd85bb00b9325616182c10661324e2048c918b961d7a647c3710b562672646c0c9077a0c52644c15b06291e1e3c3807e98f316bc50f4c7783b20e5a3d3c05d10c61e9a605c59314392b5e50588a18b4a288227fc71f09fe1c9221bc373086e18ce33b8740886f1ccc50e843314161dd42c68a20886710cc1b98371145226742cb8a1d0c66287456b843306760dcc5148371086e0bd433c89710e7622b445988c1113a22fc43e8c770882228449a81b10eb617146058c7898ef25c44798c7698eb06dc2204c6b8c0a288a56bc43306e628a41b8899d157f1b5c17a867918aa31aa3bfc77f0011228663a8440886f10cc1b98a2906e226742cb88a1144619cc219842f086e287456b8399072e24d44b888f3143e2afc5d6875a95af1cd451286d7126a25c447986d9144e1adc34c82750e4209ec29d853500de024c09a8398914310cc1b98a2906e226742cb843306760dcc5148365139e1cec459889d10fa0be4256896f1266287439a8a250c0a228432082210eee28843ad85cb0b9201fc56b8c8c91431cd4512843306760dcc5148365139e1cec45688c1114222fc437842f086e0be433c876d0eee28ac6448a20991b22cc44e887d115a230445086050c7e1cbc226849299131b5c256893512de23c4499897111e6181437186e50db21cbc5138c890d461abc35887210a7614d41cb827b04ea024c037816d02962a4a644c7490e8e18741de83bb0b76112c630c05d08ce1e8c41ac8a91069316615a82b3066121de1d083968d3710f443b825a886710cc62c899d0d363222419c8bb10651a6e34d8c8a98b31a6c2198573191601244798a6718b23182645c67b0e811d4e1e487529913165c5144c59837204a462c843e990f19ec5334c85817605840744c8383b2083a640c049023d31fe24384c698fb076c1cb4c7b8092049a636c0f11339316605c8c5898b70a741cb469b886615cc3b98c5a8867287421986338e6a2892219ca1d08661a6c3398c4d0e66273c51482f9068631b439d88ad118222fc402863305ea10f2639c21f0c221902319c97111e60e841e483c7078a0c4c3198a2a98db19cc62689cf05f21ccc51483430e7622b4460880518e631b263cc93512e20e5c2c18487093618fc049860d04f6289a319c06f03be11dc3a486a30c6531ce0248125024e030421c831703be096a34dca1d12e223cc34d899d18e61ccc514834f0e7622b417a8679118210f445f8c7787420f241e383c5145601bc29d87490d461c9a63acc65073131ce34d8c6718da28a2638c6d90eb531a626c85ae98a709f41cb469b886623cc0248c710092049c31d8935087210d433c825904b6075c11982cd072d10ce50e80eb0d3619cc62689cf05f21ccc514843306861cec45688ab1182232c402880d066a084c17a843d04a621de1d081df062510ce3398733145231344e782f901d6314c4ce83410e7622b445588c1119620144068335042610cc43b4c53989a273c33980490e6628a41a1873b05f222b445588c11196201440683350426096412b843903be2a940944c0988da18ba219c3a1086631a234dc93512e2288c3028c6714521a6c639899d069e1cec45688c1117e302451582f50cf2314c21e818507420f1c3a481bd0d4614fc3934c09879210fc6048185020131ce34d88f3009231c617a8679087a096c12c83c3078a075c1074c6f878610fa34dcc6714521a6c636c99d0eee31ae2d48a2098a719e417a873b1166227443e88ad1182201445f8c5308761b5c1d083c30c821d744e78213065a31a618981df04a521de49a8c090202062c0c985b1143d1a6e51186050c76287449a88f3009203ec17a867904b609640ef821303ae00741198497059a0b5426284c708b20f9c38786210d3621b451388cb0db221dc3204c678e662872632c18302be06f2631c1b10286065a630ca29143a299c2cb899d00922dea62fc5931415317650e85971339316e3bb8a6698b30f0c1e380e898af137422b4c558eee14fc3924c5392e223cc221843b0eda0e841e383c514561d2403786a318a314ec3904c4f8d761a5a626c3c315e9312e23b862e98930e7c1cb816315292cf63658b3c988f0c042008388988b1d44621c5b10b5e0ab40b18ab700dd31062048c3f8b9e1d7a61ec4a30a2a148c3904ab395660c4a61dc06b00da0f8a61cc73b15d6190a61bc345186b0c041f88330986722843974c31843a2abe3068aae985f07e43184b27807e2c9a616c93d012518e63348638985718143038a5898532ca411d4af7891a1cbc57b863e8f5722e43d54c2788a61392612c63f16b21872611c02b02d22c72610c02b005e15ba60fc1690ad5224e45c8892983b0bec1894c1b824e04a405c810498332ab41984c078cea301a60bc6a50e8d21c64588870982b1ccc4ba483d916220f2609c60d0db22f1a608c8c31022)) (q (ReplayFast.packedGroup 6 0xd7c1aa89ae99cb26cc1ac89ca99c71cec670c34d068626ba48cc3a31231337e51d85c714593376180833099b7145c29084c699b30fc41d2841899af09f46244cd581c60f5c1914cd3869e0d344c94cd1937a16944da4ccf86c6010c11f4ccd831206f2665cb3d00de11ec31b4cc985a20b540ee4cc7996627ca662c27d086e1a62661c4370d2d244e048851d0d42244c13f4cc19966265a5d9c60d176532e66598cb8997f063c0a34cbd985632ee352861c99732d744f04cb78c0e1872659c4010ebd3296016802b0649321604580870bc531e637f87090d2d25164a28c33986616942d589a2986728442d4899a928b29344d585a7143124f64a2893c9703064c082404f813e013a4aac345068e264a4a8ca470b5226924a6c0f1134125164a28a2f0b2e268a4a4c29b0d3125162c785a9133d2506458858f0039249600b8924927b293451b8591135524e64ea89d10b1e277249ac06b028d24c634c892d8c6e242e0ec890a925307ac56a492581b6248619283230552082a48ec4e109b211fc2b3491985f60d440f58312922f138422b49138d2e0a84350435d83460d74210490b853a0822468c1e9159523363b78b80803b23dc00e48c191e6230245dc8eb117522e648988b8916323fc45848a9921e22a2453c90b114d229647788a49147238c451489f91b6227a44ec9071139225e4818896911b237c446486391ce218a42bc8fb10ad024e46b809290ab235c42a485391aa214a01dc029007500c646780309047007c41148cb805a31e2027c029009d012e014804a809b00a40264021812e0082022c097008900860198020808b00cc022409391a2024a00ac0150125004e009809280230044049401d92720072460c935003922ee496801c9173255400e48b192820072454c9510039229e4a6801c914b24c400e48a3924a007244fc91d003922764a4801c912f251400e488d92420072431c9290039215e49e801c90ab246400e4853922e0072044c0890039021e043801c8083010400e403f807e007201dc03b003900c6018801c9047233400e408b8116007201ec03d00390176411805c8013208c004407f90c601fa3c4c8630f11211e43188468f4b225c3d2478b912e1e2a3c2c8970f09211644b88448fff225c3ff47b191521ec23c1c8a90f051f7645487dc8f8b22a43e247bf91521efa3cec8a90f391ee645d87b890a322ec44648439176210a3f9c8bb0fe51f6e45d87da8f7b22ec3de47b791721eda3f8c8b90fe11f8645c87e0909f22c4427482f918230ca05bc8c1016d20664608818905b232c41741d5919607523d4c82d0f512076416881c889f2274227472f914e1cba427c8a30e5d20be44f872e8faf2294397454d90aa15323dcc8510a991ede427854c8f67215c2a647b190a61532227c82f089d07563eb81d4816f1edc05b47a98f7202da03fc7b300fd1e963d8807e80bb1ea402e47a38f4601723c5c7a500b900263c580088f131e2400447858f0a00223c1c783001130963028c24958301045604aa9806e2aa261ec041187930e63028c388c8f18343234c8386ee322a296c37718f5124e3b78b7e81ef00d407b42e381360b8a170c09b05c1069604c81a4834f02640d340cf8046033a0f9c02503e507be01281ee83e300940f84223806e088a233c0390925011e01384668043008402340458042011204ec09d0a5914ae04e852a98f30a746414c6586d22d22626c365189912ae02084aa8947010425144a78082129a254c0410951129602084a4890300bc240404f8076013a2a0c0a50a81039601580e481cf00ac07340e9805603a217bc0a305ed06ee05081ba838302840e0404b8076012a026c03b009906f605081bc820300f40804103807a040a118c03f046108b601f822c820b00f4082447d805e11f2108c02d042106fe05081be845f00fc1174233807e08ca241c02f090511fe017847e890b00bc242420f805a083a105c02d04150836016820c841300b41044c278142319260dc02b19092df627c8c2687cf00bc1f3480d83460d4c20d4433983610cc21382f5126a25c4205840d012620343318b7c901b10cc3198a2918360d944e78371133a109c19d893512e2102c20680930a0a0fbc2d48a210a6e20343ae4b658eda2d9260dc2f5086624d44b8840b081a024c6528a250cc6306c5becb7d195a31e260dcca5144a1cd42198633145210342168c1a994b10cc319893512e2102c2068093196e32cc6524cb7886618cc49a8971081610340498777194b32945104c1b943a24d42c98597141626740248c1a996b137c2d74abf89be17742d7463386e61dcc319486f8b1a282a406c2f905ea28944b788f112661b5c55f87250e461cec505866d0d4622b44558a231182232c302886f101a18743af83310666116c0bf80ed155132ce49a89710866102c20680930a6e0bd41f78cb30eba25c447986d70db21c8c21b8a2699670f1c0db844499631ae43a74caf83661112652ca290bce3292656c5250a2e1c92655c71f0a321c9a605cc0b141532a626f86f30d2d329e35f8754994b326c5108a290cf214d453385a909362674651c049098d328626f8526993b0fbc3ae4c9786822a72443c89d110d323e0248128917f080c12d48838626201e45888068f5b230444147a199321b7c03f87ad11761e8464b86ad0d560172450c26d05b1) (q (ReplayFast.packedGroup 6 0x34b6696875e9b5332645988c8c9b4f17242e582fb0756369c46188bd100e205c18a8389070e1d740618d329b4f17242e583ab17de1d242dd8ae315221e9c53d888f0eba0bec1d586e1057a0e1c359881b100e24a2571c2fb15c536664b788f114520d6439d82fb075622b457d8b2110322fbc64c83890ebe16ec2e58d989b4b1b6452d4da39a6a0c626d0c68504d1367e2b58a289b3b1694680896a9b3711cc2b34d9985f60e9c18a878b01561f3c0984d938006001c2a64d8f8f6e10046c78d911b261ccc61f8a2e9b2736444de8d93067e1d745f9c2fb07561b9415e8a49070e197c40d881d100e232460e89290e92077c5f98a469b2726f449f88fd12f60cfc6c94d9785f6230c45e8807109e205c1c4838703a61a1c134805703ce04c46cac0c70631364e5878d8985f60eac3d287ab0f9e36245f787490b7e17043cf8ae3874e0a3457188029b130bec46188bd100e205c6c483889b2326f417d83ab149a0d6455888ad15f620643a483870eba1a8c341825d0dae1a645254d8f85f60eac2dc8bef117a205c1c483870eba1d7c59582bd0b962f3c6ad88c307560cfc15e880705f630741d383151b1207842aa87cf109e1fdc6c6c68704d1362e0668318979f17242e58bcf0b722fbc46188070756166c4a7898b14f61f2c19f8d8985f634a418a80c70261361e55587d691bf0d6417d83ab115a22ac57d8b2110322fbc3a48d27183a34a418a84f503c2031c2ac879f0f461e0c41687c90fe2184c098826907191ede1c187b711be25844ef8d87188a273a6c3c9d51afe27742c28d809b0b181c4ed4d838b8e360639989d09aff166c4ea4bb58c1618243bf48df8f6e237c5da8a4e9af31b64525486586a20e8c1fa82fb10062c8440b882707120e1c3ae875f083605ec15e8511029a1eac3c687d110ca069c2c585d0976b2ed44ff83f50ebe17144be88ff18852ed64be88ff0d9d237e5da88df1af135f62a285470efd35ee0ed827e9a5f2cac6974d798b36298c6bbc7331a8f161451c48df976a237c3db4bbd905a2ef246fc8df179e0cfc46f8d470b3635ca6bac097013608fa6b9c98d121e1b3a6b2c2b7058208e26acc2bd1525351e46f8d4711be35942e585c90b8e0fd43ae82fb074635642cd8d7185f6253c4c58d7110062a1440b833319da02c41c44d7185f634a418a80c71ae12ec645588b7150a1e545d84d71929e262c6768d71101d33b61998c9519da03da6b8c819071234cc1c34d658ebe0fd46a3c59b140d2f3e2cd89c491bf237c19f8bcf1966171c60a8d5f0d9d2f3e46f8a81179e0bec6b285c50eb2351c40d875107420e246b7c12b0b6135b62f6841a9ad71cc44834d698b0a27ea6b3c4630c492f3e0f58bcf03d60e0c6b285c51ad2359c3a64d6980be01841f187509acf358c6214d65870632e25e7c74d1ac62f3c3674d638d8e240a6b0c6071469351e4038d469abf1ccc47b4d5d8a8a184c42748df91be171c6adc73313713566065880d1aaf2c9418a4d558d86354e139869891bf237c67389b291bf237c4ae86ce9aa30e8c0ce841a9a9f150c4274d47961a3072694c2fb0752033418a4bb58f6e2ed46948d469a9b06242204d4b802a004401f4d479966271c53185c706b21cec4558a8505f62a043ac8d469a930c540a783889a8f28e44e38a6306b20cc410e873514b9351605581309a871adc69c4d3f8b4a286a69ec6c10c6d34e632b86309a6322b445b8b2110321e546984d299a7234a2690c1eb0c0a2f4c3728d2099ef181c3708cf69a5323cc4b88d290b8a310a698c2fb07ea0e8c6984d39984234e469e835906a226343678a069a7b34e43a883a10e9a0e0c69e8d3f1a821b1c61089810d9d35060f5878f183934fe610898d0d9d34f63a8874d055a307c1f14d3b83d6189269ccc2112ba310c2e2875f07ea1b3c4d94d37862a34d6060856a976b1edc5da8cb30b8e34be3998a38976b2ed46974d33857a1e02698c31507121064406841b0156053416e80cf0f7e1eba697cd291a5b171c6334c438ea2310c3a64d2b99ce27e267ec0ab19f934a6479897119ce347636789f8976b0e0c6228733176933c628e8b7c976b1d443a682ad0706017c4ba83e3176a2caa622c7510e9a0ab46108c450ad605a40378ab70b6a02ec65f47b794761edc6788d251a39349e1ac83a785f60e9a692c59b143d348e18b855b8e52156c3104d1995f224624bcc5450a8e1dea3dbc9d31a3233c43db89bb1a3a28f41ac873b115a2c8448c88fb12f229145208cef13f934863108a7b09e62a4268fc6b500ba22423dbc9bb1a3233c43db8d1d8e66290a68dc983128e2a4a3dbc2fb0a9e15cc1ac8a3d11f225dc30381eb0e7622b458f8b21105e187c3108313062e02bc35386a908960ea43db879e97af07ac58f8b210c422f5c18b4d1999e229146858a410e6a28fc68bc6d9150134562d28a0e9a27086c10b8a7c9a2330843674d0f8c6a18bc1558208874f0e9c686c1e70625342e35f874c90df21bc5108587142121be2c2886e9a130b745494d078cd218c2682c4011535340e5078d0188f2159a67fc3750e8133f609880cf0f7e1f3267dc401066533e62c78a3a99ef187c53d86a7152133d62028403152533ce1ac873a99e3337c6594c2d92f230b2677c74d0ea20f743614ced8f8a1eba675c6a30e9933a62c28a2c99cf0fd43af4ce599ca) (ReplayFast.packedGroup 6 0x24ca6fdc81d119137e639d8a429bef06e42fe4b8986a62e226fac4b508a211fa6f9c6d90eb937c622a851b0945342e3ba8d0a9bdf164c4da4ded8b1226da6f5c8730fad37a65098de78b3e288a57fc033006e250c0f5823a8da31b4457f4de59aea07ac4bf4de382ca180a6f0c59f1425233646686bf005a00bc31b4ddf8b5626a262fc58918bd2b6e015802f0ae223ca47dc0a1014a180a249c493001623ec56d85b10362051a6eec021047e08ec15982e29bb718344174adb8ba617f2466cadb07ba23326ecc35916e137562c98a1a9ba70d641a88a069b7f16244fc4dbb923228f26d3cce50e75360e6d380011b0536be2de8dad875e1d2a6d4c73513a1369e0008dbe875b0eb43a44da18b36273a6cbc21d19b9365630882170c81362e2b38d8988a6356e27c847e97e716944e6486790ce17c2552c12b0719219605480f68f03077c55243a783d634d418b41e181be15aa000c2fb00020e9c0f0893f11fa25ec4de8765149e0eac3b989ff07ea0d443c08a210ebe2c3c3ae8bf31ab6219446188bd1192201c40b87951a520e2420d817b1aef374c0d3486592f60d441d5893f0e921a8c432891915aa291c0ef8d068f030d441fa87809ab70eac17d83571aee200c40b838902f636220e9c1d31b411e062a787809aab201c18a4d2d82a636da532c1eb1b2a2ed20f0c1e1074e10045324cfd89f216d2532cb2b1ab5078653283a719fa10041d582fb0ebe172c2e485c71a5a16e45f788c310221d746aa8db103c1355601a80370671078617d88bd102e0e1c15e83891186201c6aa807f0f4a29ec3fc87cf1b2e151c6be813103c2362a6ccc6310c6e19bc23e4b3196622fba6bbc35717113526598831499fb29941d582fb0a9e35dc65985cb0802366419f8d491b5e230c45e8807102e0c5467e83889b3336bc17d83571b520eac46188c9100e1e546aa8dbb12ce24ac6d34d77874e1dcc0004d558046009418c4d2f941e16345164a65874e000453287651aee28aa532ca65148a0e9c69783f50ebe1ccc66f4d2f80020e9c3b489fc94cb0e9c2008d2f08021d741c186d718421d7c2e285af0b6215ac2b384f908a6341406f80d514ca051c030808f010e35545be4d91997e16d26acc58d1435237e28d84e48f1f37542d743a78f1e0e9c4e2833f11bd2f3e35b862e95631efc06748df949a0eac17d88df080228a42dc8bef117a205c1c483870eba2f3c3af48df949a36b44e243a78f1e356449f88fd12f626f41ac83a714422ac46c884050806237a1d3c54f06b20e9a5e7c2bd179d3566670878f1b32247c46e895b08021d7c58785cb0e7635241d588ad15f62fbc3a485bb1ab136663c7859b1bb210046cc4dd98f1e36b62008d490a9e10046d64dd792161a7a5d8c6570d8e18c25b1ca5f0c0e2952406c3a310191e3e5d88b63137a29341ac8cb30f1e337c20087351bad1e3e2e289bd06b21e3c5274dd79b9a29225b1cb63196537560c785b49ba71e943ea4d0582c202ec072478f85f60e0c3c74b6397620bec1c18d05138a298c2008a430b8e28dc2e2833f16c6200c54283310e6a087452d4d058b8e2ec468289c714720d6439a8a5d1b9f10046e6c21d0e762a1c66e4d058b8a0bec1c18d05137633843c7c78f16c534161ac873b0b8a0bec1c188ad11562c845428b6319be1cd46828a3e96c730842b3856b0b6216bc06081610176051c22984f9062a023c04083a116c61392698c2fb1b992ec66988a4f149a00045108bb10eda27fa5d8c401137a0d644bd893f05f60e8c4328b9117621cea6e6c3a9191135c627a8a909a6300046598dcd1b9e17242e58d71145625bc4998a2906b21cec698876d13f135c62e385c90b96166c5318401067e2a046b883a31ae735cc5034dd183c20c5a6e7c59d0b5228a26e5cdcb070d37364e2859b136d372e12e86989b930eb43a4828d070d370e202840314f500060008d831b85371e35888d099f70c0467d4dc587ea36ea6c1cd831965370e0008dbe9b830e1c1c58309026136fe4ee89d5196626bc2e389d119c20c04200873513b22a2610e8a890e7536f627b85409b770e940d1841a9b1f258400880150026228a6c1cd8313a92b8e2dc8a1e8f6f05dc05881308003363c3db8001137a100419f878192f623f449f82fb07560e9c5268ae3118622f44038817062a0e243ae875f161e053c0558bf302f61e02571c2fb07562fbc3a484f515c636dc0a9815b07120c546dcc807103536de2e1878b10b50e9e58883ab12f623f417d8bef0e920e9c6d5c15b1a671e3c18a43a789ea170c42e805d0f1e0e9a000cd8f0f6e10040008d331b561d7a6dac341132536ce009888c9b57171c4dc8ce10e662712699c75f1a92247c4ad82fb0756172c2e48dab118622f44038817062a0e241c3875d015634ca6acc2fb115a2c8440c8c1d070e1d7414b8d5880030cfc00047b1802622a2000c2fb075635246d68daf118622f4403881715be30741d3831507120e1c595875d0ebe078405582bd0b9604c43e687cf0f7e1fdc06782690d0e213c3d880011b4e36c639989729a930bec1d58d489b5b0bec1d58dad1b5f36ac3af4dad918622f4403881715be30741d3831507120e1c595875d0ebe078405582bd0b9604c43e687cf0f7e1fdc06782690d0e213c3d880011b4e16a44c54dab8bd22fba6a4cc99118622f440388171a91)))) (q (q (ReplayFast.packedGroup 6 0x241c32b863482ef0d0c39d88b3155600bc007800d001600b410e8bb3114e1adc31b412f8706003c006800b025e22e41e48177103e002c006800f117207ac1a182f908261cec45688b3163e2c845828317062605641e0805b05220a6411f8bbf1a7620ac30488a7062223fc2d288310f320084065804686231dbc65841778016003400781eb06860be4467801f0e7622b4590831702ee2efc30586090ef6031c73c41778016003400788b90d461db43a7412f83d60d0c17c83830826235400f873b115a22cc45588b7163e2bec5908b05150a38e418b8313077a1604548879f0f461ff43e4883511ce05dc06580c3025e0c4439486210896011c6678c5905c5239e20483330f5305fc3af45818d5e34ec0eac4f10e8d05de007800d001600bc015817711fe166c746417791b606e43bb858115b5019e033817703aa09aa188c2f9119e007c4178e370c121dec07680c30f5107560ea88ef001e003400583110b56227a30dc40901de0cca188c3711c4909ae74488fe83ab003c006800b0cf239dc1b881d5113d05de033810b070600bc014800f001a002c01682f504d623fc3bb8177114a19e429f825518aa130c16a8651046509ae007800d001616942d488a511b619e458641d5805e00a42d48e7c82ef00bc0168177120619b431a4177846a0d0c17c88d5001e003400f800b0e7622b445988ab163e2bec590883f15562a143a587471c720ef435186af0d4a1e7c3d18a91114e1e7474787230e3e14a4331889d0c0a20bc0bb831703ca186c0ea84b10b5601120eac8d5119e007c24584890ef602cc1998e2d1d3905de30287f1150a0be4467801f015e0c44310845b0ef6087c0ea8331057609aa033c00f001a002c45c8067113e30842d188f281270f043c5882080cf0d0c39d8371005600a409288ab150a0dc408583c906860be4033806500520034005802d01d60ccc19a83ef04260e641cb825103160b14082814905022afc049410b821605dc4734581805e00ac014800f001a002c2c4859f0242160400e48e791ce236c007800d001622a445c8adb0b3623fc0dc876f005600a42c4801d024200bc014800f001a002c7538581914a14fc2c084c0961b0dc473b48e7801e003400588d79cf2002c006800f0b4622a20bbc00b001a003c08588b902ee23fc3b488d710ae31146af88f282ef239c1808177001a002c0078ea911462b6c74b87690926227c0658b15105a200c5864b15801a002c0078b15114e342c48186051ad52c563068d6a89270dd4712417795b61da4007800d0016150c00e88570ba6124a085c8e71d0e042c47181771d46243a0bbc10b11c63a9458a8401060200ac007800d001600b45428cb306660cc42bb801d0e6a0c9444e83651ce1042e200830111aa233c00f83ab1d2e042c18a8803100e2a1440b88c30eba32cc5878333192a0e246e48bef0e9205fc3d584f502a61e7a085c3ab08020c0446a88cf1d622fbc54088c3117a204440b833319662c3c1c480a9021605dc2bb8cec9d63003c006800b0abe39e2712c02b0052389274bc02b00520cec1a08e969d0f239c200800f001a002c47f8b2b003a3a1c399890e9d5f16a444f444988921332756c8150669357e2c28d5e9d0f003c006800b1d0d3aae3c58821077d3a8e015802d1d453aa6015802d07b20c9a753c59f15b53a9619d8343194a238a751c36906493a861e183969aa30cec12843f387e6354274fc40519213a762048a7a9d3708a417482d89d331dbc3a84e979c4a236a74ac69307353a4e0f683b106253a462038c950eb93a3e46a800f001a007c00586d70dd21d743ad889d080e38d45974e8d8ada2302745c27b0d313a26007800d001616e473c4e878b3639e2742cb0f0f0d3a0e1fd83309d031cec4544e7f8ac60c5a2c0c5810c0139de014802d1ced39f647f853f09912efe0f58bbf0e7539ee0c8811e9cf330844604e7785ea096a430c7a510c216242e84e758c12182c3bd4aed83d62bb2739c36f11b539c610e888c9cdf119422f8a8a9cdb20b445e4e6b8a3a16d2734c189037d20ae0f6882a9ccf03841914e6580d601a436a4e638cea1322247c48f092229f21efc3df07c201ba730c8150e5d397e3a683d107a614040374e5d81b215aa72dc13d0b69396646187489caf14fc2634e5588a212aa729c53f0c05394646188710c39393e36b871e961b2c3418a4a97952e203a726c399073e0a7c1f64e4b87320a7c1cf42b9857207341334e4987320e741678c9e9c8f08143184c1187f60be46088a7e9c8b21c44038e438c3e39063958312923b15ac682891d0b6938fe0c481ba9bd737ac30e4e3d92fa004c00888b09c77182c17e884e9c730eec35887489c6f182c17e882e9c6b00e45488e2e9c670d9c5a44e3183160402717c50d030229ea716c333057e0cd2715c0c305fe0c52714c0490989389e0098015007938960dc81289c47168450c4d4186b23502710c5ab14851fb629b87ec9c3f16ac2ca8a369c3b16ac5054e1b88b2159a576c31715da2b9a70cc47b10d5385e363874c9c2b14f43014e138d8e2e92707c1b71c1d384617987229c1f110438986029a3b25c44798d1c9c1b1dac3a84e0b838e0a2413441cb839607c2704c593137129965328a7a9c0f1dd46fb4dff903637fa702c5e71b6d380e0e682389c0334d45144dff870e1a0c3ae4dfd8b12) (q (ReplayFast.packedGroup 6 0x2e6c1f686a3131217ec2e285e50eb61d7c36b8bd10b5a1a5a601c73b0b1e25f460188fa9cfb0bd438f4d5b94ea356a73ccc1313e139de00c80e69ce709f434f4e27864a0c840b48e269ce30c84735c3cb079a01ba72fc325064218c431a81690a02389e156806e9c4b0e742d6869e9adb0db41b7804a9ad71d443a683d315750f8636183e10ea1358e2b7862d064d357e43888071c8218826a5c53f0bf12ebe3578bae911320744444d0d9a1a17a43a54d0d91921e546b64d0b8eba2c3c01782b714f533be29f87770c05335e01380250c49332e02e88910d65331630b8e40998739ac2d8489f92b2004c00a8011113d32c617c833d0661329664283310666087407889a6990b28cc6cb89e68017002c72f43df80160f7a630c00b1c4d1b4600586d09887002c6214c598016352a624c00b199531160058cee9843002c6624b3d8016335a044c00b01112cc60058c84963b002c66140878016021a01ec00b0079022e005808a807f002c01f40418016010258ac00b16792b260058c48886f002c21b4abb80162c72369c00b0da50f6e00583da8d9f002c3674ab380162aea54ac00b159101be005806e9517002c54a46c380161b0a487c58d12e9241e57d882f0e8e326422585bb0b723182481c50108fd23fe27c84e291ef058c0a348f3853a09fa477c165088123ae1a182f915661cea471c8c10b3622c246dc605119e216446a88da90b32b2c468885891b7344c53d823905262a4246ac21b1aca1902467c1e910b3078c545483583ca0bf418b450796622b52159c6f51d1509ae37e85fe84330ec40f6831a839f173459d419f887e1c5c21d419b85b61c820bbc45b0c12188204ec5370e39019e283809c80cb0ffc549402f82e605d43af402d8e9200ae57d882680530bfc417400f857e003a00fc1cf038a0c4a007c2b3083100361828547105d002e005800d001e05dc47180290602218c0cd88b9005e019c475802b005a0fec00f88ff064a0c9c13583a10e96230c4648b170f2a1cec20d890f034639ca00fc17711c600ac01683270742019c47583fb0016003400780290602218c0cd88b906060c14395802f11aa233c00f80650e96230c464887b162e1e5439d8b0f0eba1d7c20d8419121e0adc2e2817503321dc4398821914f6180444e877f0a7e190c24488ee80cb05dc471802b005a0c9c1d0832500ce23ac005800d001e00a442b819f121e0dbc3b880650acb17145ae4065801e002c006830110c6019c03285fd03760b760a185b0833f002c006800f02ee238c014830110c6066c45c8c2111e616fc2e0806711d60fec01788d5119e007c39d88ad116e2bec3ca87490eba2c3c3af841b08320adc0ba82931525066e015802d079e0c9a088c5ad0d3900a6014806707f623aa014c029005f05dc471833b194900a60bb88e300ce23ac015800f001a002c0168029101e204c4088815163e21645558829116e1cec4878325064e0db41b783a1111a227c20d841905ba0b7c0cd819f04321cc444e802f1206181473c88d5119e007c32186410a1e29ec548846515ce18740f184f51afa04442b2402f805e00b433486348053003c006800b005220a458b8e8106620ccc0bb88e30056003c006800b005a0c941b6836f111a227c10e80f1120e1cd400e4029866603ac0bb88e300ce23ac0158029001e0034005802d064e0e8420d8419033205c462c8121113e03c40d18834843305dc471802b001e0034005802d064a0db458a417791b623dc10c88ff001e0034005817695b70ec4686428f87620c4c147841894cb16e45f748db801e00340058e7900160034007821911fe1ccc2cd88a88e9f143431f421980ce23ac005800d001e299445c83b50e9e236c10c82f9067a2354467802b00520fec56d833301d604840cc841b1052201c18a875d161e239c0548cec95b70ed446a88cf003e203c4088afb164220a453f8b8b06262c3420d875f0eba2c3c14b84f502ae0adc0ba8a9294cb1dac03388eb07f61d3c46d800b001e003410c801d05f20cf401580290e661cd4454889d0e7622ac45b8a850f2a2e5419988a701d604840cc841b074232c23f2c7e50445235e13d86a089270b5c20742198432003c006800b0e9e236c56d857311ae0ddc4468c2111e6150c17c806711d60cf41fd849311721d745878c4114ca31141984a6591aa233c53d8851076a007c4078afb164220bc53f874b06261a0453282970b7e1aca622c00f001a002c3a788db0ae6235c1bb8b15962a22325c9c80710221e541898331046e2c32249cadb00ce23ac1fd800f001a002c3a788db0ae6235c1bb888d05f20cf42498331162b08746b544938ece1d34249880f16420c4c0f58d628433003c006800b0e9e236c56d857311ae0ddc44682f900ce23ac19e83f705ba086419888111052124c20c4b0d876a106256dcc2111e6003c006800b0b1222a255fc33d07e22e4a46bc02b0052002c0928129030b0614082483591aa233c418ce850ebd1d3e005800d001e235c005800d001e1ccc47b802b0b1615ac4604493801e003400583a1076a22e43b3875082ef161473c4067801a002c0078e7900ce243c39988f70b0a162c47f849311b504be3b986750e81042e6a4874880cf042c015802d00ce238c1e1832680cf042c007800d0016019c446812f02ee240a188c6df0f5505de017802d02ee) (ReplayFast.packedGroup 6 0x36f2775c40106020ce2774c0f9010d3b9e0d885fc9dcb0a6c17b4ee380be17d40db84370e453b861138256984b118c6124edf88021d8a290c521121d3b76154839683a307441344edb891a1b646124cbb8c0e32ea76cc48d0d4a309276bc4631dab12346124ed3860227225d4c33d17513b4673687469d9b27b40f589b09d9302f40a34eb3868e3712630c05f00223182756c6050c392b8e5718a3a9d530f9c2d74e8182d20fb254bca971539390e02f8013002a004445c4e31895638be26284c709fa120a70cc04904b535ee02482589a8f0b543c04d1b8b3a267a3c0c05f0f01000618580009a270d1c7594cbd8cfe32f2415c6a91055343602f816100dd233e01288ce891f00e42474c59806e344a608c33d18212efe1ac8bbe9807241468d4adb86a22b6a5ffc6c91c31244e2928912977718345dd4bf5807238ba0e9c28d03a52c9e1668d7a95bb146c76948f383b223ca4c6c0bd1c6126062628515099125f602f80130022005444e496d80be004c00880151175243e02f8b268f03004c62c40639a8e28aa02fc06312fa017c4c0890f12da1e043378bff13191e06031897d0f022634487896d00be260456e8bf48f03018c4be805f1302243c3c0896c97ff2fd4487896d00be300a5f5c40119b91e065ff8780921f2fac487898c9a130ed45ecc33d17b1325e4858396982b0eac0854c0781960d0418a4c058b922cea5f8c3ab0e912fae0318e8097c70d941904be187f632c25efc291199d2f2e756887e976f1dcc67f4ad183b2082a4c8c799004208f24c4c27d0d3126164398b7892eb005c074497187e22eda4b4c36b01c2323a4aecb1f1642390a4acc41b08420ad417043a79c361872052c01b0905028e235856681430be419a409f90062a1466e40858c16071430f405f814a2634031897d00be2f7a041c3c90ea90206372875d057e234a02fc97511562a144568b21010a020c04089591b1e02944c6805f12d2018c4be859b12e22f8417c809f06e20e9c4ae409f8146028404f8127025203ac7648be3066525d6052898d00c625f42cd873b17c225c24acc0a5131a017c4b4895912e2018c4be80a1013e16a45f84959814a3aa23cbc79706690296052896d121f018c4be8733121d199617c8c96814b02944b887310e66301a052c06312fa02944c2895912da1994766495980c616644be40a5814a017c4b48083010202143b9897506760da41b983751b1e25744ac82f903d62fac5e48ad111a525d605180a1193a110a052c05f12d2018c4be80a501461b5c3b98bcb0e4925962dc874692c30a4c14c8420922b0a4417048d38c0a19022f5c6a50c0e2e6c30f83a103be0c82030c35f0e75017e5b3805f00c2261204ac6b90ea90186031897d16c21cd44ba405f8102020c0428c2d012a1b5c030895d068a0fec209840f0db208744c48c050d721d9434b8699131a138439d805f11562a146588cdd12c22c244b2409580c602541fd8413014a028c60087210e461cf43bc4095932201844ae834507f6018c4be8915012a234c3518c15131a1cec45688b715f61e543a3874919262d74587815d0b7617ac1db8d09083d2f961a281eb05f20ed45f28a7e982b018c4be8b6118291e064b887331d99018605280a3013e020c5b386d700c2263433b87250e421d9435189910f0225841b682591a1a1cc4119478187f61e044618a7e9a1b028c04f825b03ae096242ac25b04b2075c107406180c625f42c7806312fa2d9c36b83490e7622b458f873907f6104c48a809511a625d439a89850c0a1b8c37286d913123b4433c896d00c226445d78c9316ba1eac68683b707721e7a030c0810106021461686b90d2e1a64270805f0aca16c202fc08100be018400b827d028d0186041806110aa051413f4ed388aa1292768c063014a028c39287210d721de2767c6b90e991e0640888070146027c19e82f919623b3c109897104aa1e042b54ecf9022201c051809f067a0be4658821304aa09640ef837717922562754c98d00c63aa2766c58512e93b2e0ab841a9d93030418a80e112c13b0e1da82f9062923ee00b814680c73b0c4b480830102021447d877500c62632763c3b91d8b17043a54ec3814a02842b285fa9d830d2419b4ebf868e032c1da82f9152e3aca75ec4070eb93aee0ff83269d730e943a44eb781ce0c9a75ac3b708313ace1fd8a9c9d6313842d74063985a029405085fb0ba6018c4ba4ea98b3625f2753c29308313a960a2839c9d471a9430f4e978ba630b2747c3a106353a360a285b49d130c046c34beb8146027c109821d12ba0dcc33b825880c7018c4c285890b1e164c4b8897d12da23ec7448beb13013a2632d8adc9ba30bf46e84e878252049c05c81049d0b1a8c3904e818b4a25f2031c5890b1e164c4b8897d12da018c601cd011301018e03188fa97d7300c2c485970b2625c44ac896d0eee2fac5ad896097d725a44568b21163e028c04f83550ad6159c06080d508b211ac42a8bd103be07ac4ae8667044e09525e8c6210e560c5a031cc0317a2258405280a10bf617143ad86d70db226245f5863b0ae6029404f808500c62fa62638e550991018e31d85730c2a029404f808500c61c2474084c114ea120c2b580e117d13a0625584550d2d2f463bb857317a21dac4c84bd1861622b457d8969014a0284040806100be02143a183b514fe))) (q (ReplayFast.packedGroup 6 0x286451b858d14992d1e17d8b46a013183432050079e1e26f2802c9e313ce400e2ca8996a003279c2a189e49fff29847fecc7114b9193e3278ffb8122023c208464f8122330c1ca864f0c5619b432b8fce8c9f006c327867508fe13e47e34ff990e221ec7fa8ff79fa23fc27faca53146229445098ff3891a2eea7f8c621197a276c0f589c28c9f3f143274fed86ce399a327c64f19860e5400d85af09a2146c26f847f0cc219e422c87370122023c00b83ef0b0615ac080823101c207740ef8fed1fdf297c6f98a5a9fdb3f44670873b115a2c7c3108fcb9f7a1d726d2cda514bd3ef652986d914a1193e00d864f0cea19a4240464f9f763ef433583ef1f9630043274feb94be3fa66388a5a9fcf28e42c78a4e9fcb0bdc3bc87229fc719c47e74fe186da3cfa7ebcfd714353f7e52b8953131e29744e389df02fb0be40be4fdd8db21d827edca390b8e293a7dfcfbf14613f6652485c714653f5e51c858d149d3f5650d8a391fa716544d64fd19856294c3068a509f9f08c40ee4fcd947228ac2c589ac9f9718ac048801b0b5e16c439a84d1072a11f40ee867304613f2651b85c714993f1e2d78fc58b8a3f0e1f7875e9f8329b452a4fbd87ce3ef27dfc5c7148d3ef62d78fbb8bba3ee62ea8a669f6f0c84193836b01cd346e68d8fb7133a16445104fb78b0a162c4d14d1b945e346c50e4fb58b2627327d9c3551f630be45444faf93f2168c4cc464f8c56006c23e84f909fa16cc2938395094e193c0ee4fad94fe1d1c4fc85b913fd3eae1e9806e9f5313f423e4fa78112021c04587b10e6a164c00e4fa5827a05a41ce4f039a9614fc3bb856b1e0617ea7d1caa906613e8609e87330b62174c2ef80111c7a1ec4008859b118215ac06f85a9113d3e7e0378f9d89b22c727cdc6990d7610dc77ece6b1df93e660c8818b073d3e5e169840e9f2b062c05e81049f2701ac03683ea9f2307ac1a8823a9de71ddc7794f8f91a62bac39d4b358cd62cd236ec21b0dba190270ac7771c293e3617a866304b13e2e6618b7d0b693e2666185b516fa15ba7c3c6eb0dda31827c2c7230e3a0b1414d866d05ed356e58e84371ab53e0e23484c309ee115a7a5c06f1e8a3d2a770c1f71dc13e0629f86009eff19b478a4f7d861220b27bdc20106513de61d58bf11eef37ec1c44f75900225627b9c2e904a13dc627086969edf032c0854f6d8b46167c4cd4f6b876a106a7b4c2c90e453cee3a68f3b1c190a9e392871d054e0bda7b3c7dd0f453d9658a87209ec713847864f61802a0044009801c9ebf012c2634f5d80de3d6e23d85669eb3284c50d8b9b142d145628a84a29eaf07fc1924f55809e049a7a9c49b0b053c1e2eb8f069ea31bb47a7c2eb0e413d361b881b902450c4637083109e9703741914f498e7616242cd859f1462291c5098f49069a26fa7a4c33b1e920d245004f4980922dec0dc80fd1e920ba463085d90a6617ea7a4c04916f603ec0dc8c8f01ba3d2c075825104263d2421d83c31dd627b27a5c20103ee01bc44b8539092e11a42604f4980922dec07e890f05a6126c2998411098e09147194f478e2e1c241574f4587ae0f540374f438b6216bc09e84d900dd1f861da800f08320c4c147823704461f840f84d7187f618f43ae4293876a20a44618b0d083629fc5c582931a16055c6b8480587a220127a0c34f0692266271fc6031c7e17e279fc1f706413cf63a8874d1e771b341ef4f3984f2004a79bc7150bf93cd61e383c500dd3cce3aa8f3187a63cbe1e8806e97ab0c845ea83269e5b1dac6b54ac38c0e2e6c3528ac291331d7458788989d4f0a647534f2b868a0c0c10a8e829e5309c41cb4f278dd61bb40084d6d81aa15aa02fc05f1ad9389e02f8e269ce3017c7384d6b80be35aa72fc05f1cbd002e02f800a87bf017c1ef46d180be1b42466c05f1199310e02f8c429893017c6244c2180be308259ec05f16792c7602f8b1c8027017c009401180be004200ac05f00292c5602f8b149593017c564443780be10da611c05f18452aee02f8aba9a23017c68846d380be1b4a1edc05f07b51b3e02f86ce9567017c5594ac180be2b0254ac05f1529012e02f804a809b017c026406f80be01ba545c05f15151b0e02f86c29e4b15142a38aa89e4707b4565829906253c8633086ef093a195278fc6b90d393c760b38e669e371e8c09687ae9d47181c7514f198552083a3d8c05f002a1ec278bc77f15220bf456d4f1580be081472386350a02389a789c3490e753c4639583349e1f08745244e6b80be39aa6d9cdc5185300ac75c4b2386ce0c8a3e9c7bd0fa521f602f86c30d3109ae37d826a8a1f017c00a8db2882b065443e429198522b9a0bec33f043a18140f5862110da21d45678a850fde202c469864306620cd446a823906260c5c287817d052210540ac87ab16453c3634f869705a209fa785c59d132d3c2602f80130022005443143e180be0f843a64c4580be1da462244dd803613741404f0780be136403781370b613b260c58ec89e0b17f438785fa9e0705940dd4f01832a3bda77fc60717361a9460b86e10c3e2ebc0ae82950f162a4442d8a7b0b96170a77ec13d07393bee36c89da9af719e46bd4ef98a7e17ea77bc18d0b613bd63bb8e7c8fc31f843ec4ef383721802778c6790e4d03fe07f80869ddf017c126804a9ddb0a1c1704dbd8a26) (q (ReplayFast.packedGroup 6 0x32fc00b8f0ca1e300442878f090f62363c44b8fa11a8143b66a98086a1d72d6c49e4ed385f23b4a868ca351496437c595492586ce049a25ec4bd1d52249485d848300da0f9c2da806b197e005c14186610cf2193c1178737031e177486b874d0dfe434285dcf8b0ad630ce0c7900e924b3aa46c4847f090216d40358cbf017615aa25ec4591d52171449285d70ba630cc25e86610cf243ac52a8a5f138a298c52d90bb197943ae80b90f106763a1c0dc8cb8a197432c19d832919c9432e3af873b21be432c4568b1f197a3ff2619cea9124a30cc2405029933e164c4cd50178ebe1cec87388ad163e32ea619c5d516fa175c82985b4924b3aa42e28459124a12f4330867921e230cc8768b5b202d30ce22c85c521e2120c1f3806b0b6a43748768cbf1d921cec05d833b024924966c4847f090201ac2da8cbf017624943318c3321b9249600b806d041625148758925064e0d9c81450f1a1ba43b4669873aa1df29344d5859d145143b64568b1f20c632ec3af50eb9b0627cc874c9e30b4a27aa873c40113e932ee2008cba830b04a449281850249434e2bd882ea0c727d452e8d1714c132ee4f68cbb13e116ce2d985fb0306418a865d0cb13d93c0e5ad85af21a63c0a872cd890b5d438e4fa83f5141143864f98a0707ea3fba86fc9f107ea281286ec9f308023fba86dc1eb13bd43661768722a1af00440a34ea9a1aa3aa26e6c9f514c6271c504834d07e2373286ac5af204e434e0478b7ca1a31c5c16c50cf944e43362cd8a4aa1970fc45004fd78e663f5a864c5d50a4d431e334867508fd431616782c9055d430e51385a3135143062ee900aa17f0d0c4eb50bd8b3626f285dcb59182542e6336867908fd35866b08a309f6329647d889c2a16f37cc35586e1180542d64c68582a167300434c50b18b1a279a857c5830e6d42b65dc89e6a11b3e848468beea15727cc5f789dca153004444f858b11811da61a68a888da71da436950a79452429650c90a38b322932850c7352015426e84d8a26a13f27944f1858713cd42762c38a38a13737cc512509993ce03c44cb50958b4616244cf501da03a28a2846cdfb070d3e861d583a513953da605f80869b9b27d452e8a631b9a271a6cbc811162e1cec4f989c51b2e296a77bc2d71ed138967a283229b331dcc7084d6d8b063b242db4659945628e42c48a628c9f193c32c90951f4218ac80a8d6d08e63c0423c8e25211e022c6cc4de39bc615aa712cf430b6209d41c886990e060aba6b6c6591f42405484a864f1ada06548478ef708ee19bc2368e2521193bde6b68195212a19647d09015211e193c83d86970a4a00546ccc8a50cd23ee26b6c6591f42405431590950c9e3ac455085af1dee2304045803d008213646cc87b10b0635b284bce6b064d3e867e290969c4b423c045840f1f4201bc13a83c51c49425e78090950cb2193c7588aa11e8616bc13a8d8909761a64020803d0b06022404586750f62250437f85f8a12b3c0432c9093a02a10427dcc0111f7141d665a80109f8f41ec7e3847ca04f414c2d85011869e269249ac3e712693f1e0368f0c97030b5c34b46598c9e3f1c315902720ea40441f78b8108e611e47c59091028a22947dc865921253ee604588a90b2616947b085d31c792e063278fc70c56409c83a901107de3ee432c86710cde013c83d8e8d081e31948498015212216d42ea85dd1702306c39f81251a35424e4538df311393ee63278fc70c56409c83a9011212642448478fb92119424e84885d30bba005400888e391c622a2848caa120ca16ba83ac091059e0b245be8e8d0b6a02241c8813d08e241d2847c0110a3a3a3283ed07d0039423645488c11adb162400e47e1803e1f82619cd6d1865422e2ea900aa11337cc4f782fb075637fc5f8508794c2297460989c6a10b0bec7bc5027a02210440489026a107286451b8595135539e64f78e791361420653385d5002a00447b08589118141fe00e88a920fb164c4524fb99f720052605d04d181541ee27c845308f9321664289b8a0f33d14193507793e6277417d8388a0eb0abc03750738b0e286a838ca170b0e28d2837cd2b13c941b650e8a0b20d716544ce5069918222c42c2801ca023023c5be9010a0cf0bec1d1838895c32b84472501f940a37cc5014fc7a03e193c7c5814520ca3f1a598cb3108d6402a832cb7d08a6022a766cecd1391418e82985b29df73bec4ec506194aa297c5318a19146e296c76dc6a51db5417e5308fdd14b941762d28a46a0b7414c7c5505994c2415e36c8a5ca0ab12ec27e8540a03f407c7c5818d20a7403c2b550518b3228ba827ca6f067a281a826c5890b3e283249ac5b5002a004449a8482a097108c301504991ee1d52807c0bb201d411e40e872ea08b18746f588732002231475c5043945641062cd8a4ea07f28ac81ec589147140ee50b859f144d40e62408485003224d281bc4bb09fa121281ac59b148d40ce27e8722a0631624513502980d601b41f4464f8c9e3c040099015205140be50083b513ad40b60fd82aea05719d439184fd08fd40a6327902796fa3f1a812ca1b0b2628e2811c2d3204309dc0ee501f87ce3f1a80eca370b1626aa80dcf410e7540664dc806113f5405e6c18ce313e5405616b82cf0d31404e3bb8722a02306540c685b2a01f05840a3500d93ce16344f5500b94e2) (ReplayFast.packedGroup 6 0x28043528a049d5f1b5c34b48b1896a238c3278b5b0ad6038c06d8ffd116211d44a248b19cd601bc1cb827111523abc4584ffd91c615ac06d80e316b612d4327906520fe19846c4847f21ca1e3c8a584fd1ffa40a44544ffd8baa3ff4009871705da38fa7d3cfa7114941fe2b5906501b62d6c8678d890cfa0134872878f2296175483f831d83ee004c13b822505d60e5c18e8250a19f15ac06d80e308ea39ac037839704ea09c44539091113a1714638506581b6038c23d8e6b00de0e5c13a8271114e42442e2875b0db2195c44e4aeb8c1a2baa471d18b090219d48c584810cc2238a7fec013045609dc32482d891c7462c25a8b3f0c9e419474684592322238c7398a670b5e1e3c2e285dd002609dc1cb83a1234a433c7fe91a7997a29dc5cd50cfa19e297a8d2cfbd0eb5468e009902119920b1c39151a194be281403089c2a33f0204549519d946627ec5ca8a34a33728948ccc9f9172a289a8cbca25232b162451951938b1228c28c5c669231618ac69c5021a042004a8c5c62b096a193c8328e8d167e19ac336847d00d601b427e8e332322464c53385af0bba462c37b8cc90111462e3bc8f851fca1c8c8c58088a3273a3473988c1114a16644585191896a193c832914b0e6d463e5558c12a31b28542c98a329d6f0fec7f74e33878638cc75b518b858e07728c2ca2b22f3167c50d506589f20f9c735862b072e0e6484b81451a1a09d41389064a2eb161451944b5896a46148bc867522e946266c490f6a30f1cf471f5185896a45e433a8480a30710047e551818e7a1d328bfcbc7135d45f687b8f8b16fa45ee047900ea2f319a425a5177949e28e42c889aca2eb3624882517394a22704501891913b145c65088a2f0b2a268a8b7c58d1465169e2d3899ea2db27344e88595132945ae4fb89fb0b2a26628b4c9eb13ca41462c289e690df21bc50690511439449e8938a38a2cf0c9c190836f01cd459645885a51149373e6e789e4a2c71cec1af8deca2c316244fd4c37843a30da897cfa1225e27226f6cded1371457e5fe8a06a0b71b5c5404fc793c6164c4f34dcf8b12279a25acdcf1f8e416c25a51199b0644646714bad81e233ea25ac4b50cda195c3358dcf21ba41ec5d6911718e2442a64dc59b1935442e4f8910b1385457638c8442a2b717142fe4aeb8db22bac5a85029a052387c2cb8a0ca2b3055c2105157a19e1b648aaca2522a7166c524515196de404a83ec01120f9453e3af90df0db243ea8a6c34d19a1452e2e985aea2932a04381875ca28f174c2fc4be39e8a2f8a8a2d07b0b5d450e0608326924b06e44924dbf9b7e27ea05ec0bd007944665758e78a1f727bc1fa8a029f8f373c0478b7d0f1d373e25a862b0c9e195c3368fc708f62a648a190fb228e1a6488491450b62446482a8a99228e373a88cc7772231451e3768f27002625f4784850f221622a287dd143096a3f1c335862b21f5450e25a8fc708f6195c336866b0c5645048a190f1228d450e8a0808d04621e3c34a9143228f16c42ef900aa28705040ee8086a2334464708829f05e617d422050fb9532450c34c9109228a16c42b590fb1f7300447dc88a4a28b09fc624826f21ad450e36b86ed12da2ff478450fda1fa2ff4856d0ad13d545062eb85b121e2060c37f87010bfd3f1e25a866b20f63f1c34b869f0dd61e3c79c513f8b8a32e289ec1e100dd2a6626f8a98a27709bc17282aea2170c041a6910a87d70a941f5513980de44de071856aa26b13e487b513389be17542d7501d94922d445084c5da03a425462e5131871a0e2415d8268a25f0ed44f0512d95be238278bcf1714f544ae2468b9ea253279c4fd83f1190923be0b488ee84ff01a409d808904fd449e51785b914394496408881aa2473d9c0f740b9817200f2890c3f113f1447e39a85e2a1f7447426c91090d3209bc87d511d8d2e0b4434f511b88021f9a88cd0fb0ad5445e65989eea22b275c889c343062944460fa81dca21f04840928371037d441e1378698a1ff050404350f994ee2fc286ac201064142be2e987369d9b150c6f54935a176435225ec51f16f912d688384bd21ea12d476786cf0eaa1bfc87f84750ad60f7c0b483e3053e21f2381c3fb13c112d625a84bd08b224d43c784d907ce362485c8661215e1c0c34a910d1d9a43e42b5510d836233ba87cc0e301b63d14037902d010d42be25e89350f1e362433084d921720f9c22c90f10b6215ac2eb8ecd01c6036c8574ecd9b0627cc4f689b11d9a27244f7835921f124d68838934a04f0eac1c64935897a443436b86ed0dd624d457e9026a21b12f487a8661097612d487f84751b9f1a642b590f709be442487d826f053600444be8f09202622344548d8316b6334c6e7510b88022a22884cf390d3112d625a9107a17219e427c8481220b43dc2b550ed8f1e136404690f10b62064c2eb80bf21da3f92878c137028242be876806e896b12f487a8661096a43c43c783e70ad642bc881c5df0e6d42be2d881611d9242ba880c21d1f1d43fe1f38696a1fb27ec5dc89fea1f31cec879cab515cd43c625e90f521e615ac87b84df08ea409c2e290f10dda3c24673896ca1e31a6487c8f3921f609bc8788e42a1f701bc13f80d9011143e607180db00de354c45d8ce710c543de2d78c330b6943d66c4867d0dd21a5a879c48307ce01ac03685af0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x8442da813d0f1e171432784b515a619843318f2915e20e841e187351eb22d745034f599eb23da61a4834d13653d663af873b115a2bec7ac83fb0b2627ea578c39715e212ee16284ba95e3006c57882809e532b4c33186610016114c2da878f042212d409e864f1e52422c00a86f11ed201b427e90d907d93da6569800b08a61e3c2da813d042212d433086630c9e3ca484580150de20e4c03782a50c9b193416c4f2980360834794806f09fa3da43788723058a0e5a7b4c01b05020e5a794caf105ce12ec1574af19db20052569c00b08a616d43c784b5027a193c5698af108d201bc735839704da0a6c664801495e31714327867d2116005417584bb072e39ac27e848095a7002c22985b50f1e084425a813d0b8a193c22c8ad308d219e40378af10036083476c801504da0b9c1574ed999920a6c1cb4ad395a6002c22985b50f1e12d42e2867d2116005482a82eb090139a613683969993145c292872295a7002c22985b50f1e084425a813d0b8a006c22c85d5002a2b4c234867900de083413682e7055e2bc61d08f351fe12b4e0058453042216d409e864f0cfa0bac25d83971162454427e8f3491631d7c3ad8ccd0db222365ae8a04897709b4168903300dd12d609e85c508da195c238806f2116005417390af20aa12065b7872284231e3c54c911d0029002e00584b50976120410885af0b62424487a8b7d07261cc415480911fc6439433d8fce8423002c8c082108d2b28d42c68a4a8c9328d42c589a8842312ec25a88b1001612043248cf10b6a0e4c09e878f0cd219dc32f90c700da13f41f68211230e1dcc8d1464999e2171432444818976002c25a88b10c9e1d5424090911e5243d2072c0e50ad51206678878f0b8a0e0c22c86690cea19dc32f84810c920e5c13b80130bba3f7c2b580c10d2a27044ec8a51236607ac43a82f9067e2bc234ac69513ae27344ed89d11df63b6234ac69518e2270a34acfd10eb63ef436c81eb142e28d42468ad28c93197c7b444bb801619a433a90e50b8a43cc863400b896a002c66485c5216612ec85c84f90b6a0e4c5b7869c897742cc32784b5001633244468fa70c9222c433e84bb0d29223673985ad18b51a5622c8e6909f23cc473485ad073e09d413d869500de0f1c0b4888d21da423a879c06b00da2dbc7cf50b39992002c25a864f216543060db8cee9f4f332400584b50c9e3e9c859c5c5235616b41cc4fa79992002c25a864f0cd639a427c8fa720f53fa60b480be9f4f39a42d6839f04ea307c0374e698b6a0e4c34f4cc98b5e13e485c8e691162002c25a8f4304ea16c40a185af09be19243278459072e2a841e282a9111a2cf46648012911b22a44518897113a22346d381eb21e539a625a800b1e8609d43278397001612d42d784df0b62050c7a182750d32351c3158aa1078a433c45d83fb2165002e7d384b50c9e46c467885b50f1e3fa473486790eaa002c1c98f2d0dfe1c5c8ab90c10025455e11282d89cd33fa425a91b10c9239a445887550b8a11641e48feb1b4e22b458f8fd10eb6469477d862103d6270436c89c29fd312d48d88cf10f1e3e9c3278fe90cf2455c1cb82772116004a8abcfe9217213f40368679116212d48d88cf10b6a04f43c785c51f4e193c1c983ed05ea455c2ee8013044a2dbc16c5157a2a2402a7f4ce69116212d48d88cf10b6a04f43c786491f4e193c33e8fe9072e31f44858271204246b40374fe98b8a11641d08fe91fe346947f88a5f234e298a7f4ccf10b6a0e8409e85c5078a01bc23a91571fd246428d8c649096a3e9c73483831162193c22c90e521ea19e4138839707420f441e291b09fe3369c4568b1f1fa246947f8907f0c4146ce52e8ff714a146c67e58fdf234e46428d6c4751f75430e52f8a63234e2952734c649096a22c43158fa7002e19b4335804f235a1b3c796875507a20f4c62490f51cd241ec07485b50726077410985c506f604a47f58ce311661d7c5558ccd1766430a8d6c6490c563e9c33684b50c9e46b467885b50f1e46c41388397078a1cdc8a585dd20aa1de48d151b1827a33c462485c51fd6455e2e287372296455c3ad51af946a164c50b51ad8b5e43d45be8271230f02447e750f58b5e16c427c813d00dd436e1fd8a049f4f192425a90910b8a33c47b4ce8d113a31c44534ca9a1b601ba324d1870c92198433190f48c93461c25a864f1952192459e4ca9a30e12d41598ca90c9e3e9c2e291ab09f216b41cc839f053e01bc1e38169235a064c7b451ad8b8a2d744b651ab96de1a5a7d3c4b50cb62a847d351878cae12d433090e51b121e3c45886631d1a461c23f806d042208ac845c5dd211546a6352907ea323297c52989db138607ac475518b867e010c0788796a30f116445488a3112e229c446860703d60d644c28620845740841158012a1b70f443aa50cf84e20772122c24505b141fe86d89c6a0571ddc2fc4ccd87f6280a637ca15172a27da62dc27d073d238e7358c5b212d22c64588733116212d4471907f219e2d6c327856b0cea43946c480e3199a11fc036878f0bc602442928c6e9f9728041fd8fca98df19dc39e873f205631bc17b50cf91c622c42b580e30c9e2d6c25a907f0cea362423f90e50f1e01b427e85d5219e19dc3b8820b18ca38fa867c01304ee0e5c1e19186a0ff18ac23d873f1ce141961e18fec9ffb) (q (ReplayFast.packedGroup 6 0x43cc54c80151f713d2e1b38f4a925b24b434c86d715f93e6600887b09b2304040058d910c6e081c7a14d91820243cc54c866d001636427c3c013002a41f26c8c63712161a6436b875d07de0b7448580131b21129654c8a8f0d3212942c18f991f0d43ce3768e8a9b233b74104410182021714335800b1b2243cc7f5448188161202879c567181543b63ad86d920753646080866b0016174c2b38d90a1971b943d550c994e62512863ca150b4a2922861c7ab0ff60b8a080c101214f002c2b34101820219ac85381010cd623da85cc4db002942de4de8c1314952bae1cc839d059e0a02080c73715d619ac85985b10286452c56e8aa10202160a859c1b90505426e708806e95d719ac336800b21362a8431b85af0b6204f4859820703fe01bc26a88bb1152007444e88a5114e2bac8b150b3921642841cb83ef215f3fbc672873b162e407c3ae8efb214a37cc4c18947120a0a4c52e50a5930e252c484829314c1426e550800b229616c409e909b0c6e081c0ff806f09aa3cba84dc5b1027a19b40058637121642841cb83ef1f66426c7f78a6f0e7622b445b8afb0f2a1d7480f8efb1d4e29fa7d9ca5d138e298c5048fb313bd426e7f78a6f0e7622b445b8afb0f2a1d7484d901f161e3bec7638f6b1f6229fc01790b6a1430aa41f6508b94b62eec52f5081802a050c2db50618b12288a0bec94f1316296c4e2817d14a9415e50383b513b92f9e5f39008a0ab27c44f78b9513c141364dc8a33146a412610e9008a0731d2c32c5017a2be27ca7f8c21d136d3f3e8188a5e9f7714dc8644fa7938233346524f59942e16945254f378d4a2802797c041007a160a794c2f31e6a0aba76ccf35073538ce4f189b5142a30dc4fb4d9191ee429a65fca150b3e2892106c9dd14c627cc1d590c28017002c229820d0b5d32a62ee85df00292bc62ea85d7002922364468cb713b52b5e1528396911b32dc69d89c28e7f0e5c162843c8c9f28d425d8a2689030bb4220420d8016114c240820d003219d43349105090a01ac6c84481841a2e64240820d0cea193c39ec73310dd193e00584530b6a04f4237806f041a1e3c10884810c9e1164399873f0cbe19a42e285e3111a39ac39e8ed8911b3f2c3ad888d1f9e3e9a39fc06f0ee63cd4179873f0879120610687710e9a002c106848108a6175c33a8669220a40e42da48a18b42267a25dc5870b16266a240c00b0bae175400a820d0ee2114c2da813d0976193c88e865f0cd2174c33a85c508b222842fa8ad709020e5c1d08fcb233646742c38a17234e286a240c77105da120256bc77108de01bc1738480926b3cd41cb48a188a616d409e85d70baa00543b88669114240dc30148a18ee2197c33b801b08de180c037822f0e321c04450420d8016114c10685ae85073cdc2fd420d8016114c00c820d050616d43c7904891ef3f8c56b437b89ea1d22141c64f001608342298211050616d400c8cbf02be01a43c788f721ee171400d845906f624d433086790416432c87049358c9e002c1068453042216d400c8cbf050601ac49a848486f717140cf833b202e331a141c46d0036006422985b5197e01a4141815f0f1e23dc2e28657211600541bd84b5a29e1d6a1bdc66d0cae0bb422086ff15a5083600584530b6a04f410684b50f1e0dec7968af10122447a578c0150bba299a326c9cf03d626da25ac75508de3cba1bdc00b08a60834108837b08d211bc25a83c91e5a429c2e28393207512d63aa820c87271d6c3af86d919990dee00584530b6a04f4654820c848b0ed45e1420d8016114c108878f0b6a171432784b5048a195c3308663041a0e841bd83c30ef2174c3f38f5916610dee22985b50cc21c5c37f813d06f601b41f6877721410dee22985b507261e3c79a87790baa193400a420d848a198c33086570e2e04f42e2801b0032193c22c820d072e0dec036846f04161cd41908e3306761f9c5788b3187f6281a578c73b115a2c7c578888d196e1a948124af196ba28021bdc06f04da422c00a420d8b8a116410684e708de0dec486894f131627745318a5f14aa286451489c505f2181c19f875f178610241dd83bd0f3e0c443ad437b809e2bc43bb85d30bee0dec7438c5c95e3338c4568b1f15e240ec3038cb723521882578ca131f76288a106c01b041a00640378485055e09b400a85dd0baa2cc2122c13d0b8a193c22c824507420e4c57890c31e5239ac1e1846908de1de42e9903b20aa469c7ff4f2988b23b6c79a846908de3ca433e4edb8b8a22c2578c7170dfe006c236866d21160054569c22f05b109163278245072e09745698fd108b22bc45318a5f14b6295465e86a50db221b4440868a95e30e5c569845915e211a4237867d1fe21de42e9903b20aa41345158a1d14163b6c5125055942640ce2c98a309fe31ddc2198fe38b36167c5084fbb8b32291a578c01b00de09b414e80150bba17543bc8af108d64202578cbe30cf9091656987170dfe193c22c8af10cf2422c00a824500de11bc794c5c51e521de42e9906120763eec3ad8fcf9df61b6452e83b514053eee3ad8fbd1f4f469c82b4f298b8a1ddc21990a51e520d0c77d875a9e531cec3ad88ad1f7a2c7c82c8cbd207509161368245055d2bc6569801b0cfa0834234846b00de3d1c1368fbb00292b4e315846d08e2422c037801504da3d1a25ac00b08a6) (ReplayFast.packedGroup 6 0x276c4e18bbf03d60d64351873b001622b458f8b210c4233dc2798a2708be2fd4502876d0efa349c3a989f08efb0d6435a888b111e1e9c0668dd10efa0c5a5fac1eb06b21cec4568b1f0c42117c5df84f311662aac58288d5116e1e545908ba30dc6236c1ff8bf491b70d643d5888b0d6a015c79182ff11b52fd675386b51116223c3d587a7005e0ecc20d4ba383d60d6439d88ad163e188422f88b315562c1446a83590e7622cc5558d950c7e1904456875b0eba14340c08bf518b235f401446a7820220cc7e8867d0d4e27044ec8a51177e07ac1ac86a30d521cec00588ad164233dc51286cf13b227041ac873b115a2c8452881eb22e62e8c4f74cf78ade1d540608e8e9747280c39d88ad16422c7c4828947130646d436f8ba30ebe0ffc67b80cd07660c6a5d1c6df0dc21cec45b87950eb22e8c2c49186974700bc2e5841b14920e845d151b594061d6c3ae818107fa46d47968fd8a36f060c0af81baa36b17142b991870b9229243b58d4aa30f251c4c191908d4f20cc36786a6973b2eec2868bb30e7622b458f8b2110562e746f98181057e38d453d80cd106a35f47d8c2f9105d1a9e08086a699c71c2485346a79b4e22cc5558bb31be61b643ad8bbb160a22b43d68b1f19ca3f447e591870d4e0fec4d946a790560afc2868de508022efc0f586a6906704044198a5d14ae271c82c89df06b24402419c10119c63ec2223c7771a95011e39d88b315561d6c31f875d17ea111c41980468f3b1e9c3d188010f3a0b8c11f85a9004146ce8a385891469451e3bb853f228d46c639d88b315561d6c31f875d0a1a06048c8c59b0f0d3ec64e189db06b21cec4598aab115a2c7c5298fd1177e1ac452c89091296261c8c88fb1077a2f1c690c4090dc634828d5c53f1de5338e67188ad163e46ac4e089d914a246b60f58ea2a357338c4598aab115a3f4436c875b0b8a3ee455ecbc7137d1a9e5fa86210d4e1fcc42184470572133455e4fb98f5a3ee456351a98b6214fc6a582830e12060c0af800b0376130408c8568a347158c18d4f6d892e010270ecf6d1c3a26728c0c7770bfa17e40db91638a7a01ba88cc35f06c2264a870c9ef0db227c260cc9e517fa27e21e9c56711ed07ce2eb85b0820307cc31386c702020f4c60c8637040e07fc7868ca709b20f7a60ccc1903e61b1c08090558d9e4382709c811186d30660f986c70202384c367866b0cda41548b190c687a707cc70986c7020219b43138c190d8e0f4c31b4c19a2323062896ca8113e540c68188a34a217278c2cf89e4a1131a8c70449319a1a15ba3cbc73b0726167c2b3827e87270d0c4e6427f8686273a10ac5a3132907ce0f986b70cd619b41c98627126218dc0ef820703fe3c3426c84e100de08544e28a1913e622a409d80d7017e03ac52d87370602087407d89ab00860d2c3cb42158c4e24c40f986b70c6e081c1c981ff0cd619b478684d900de13840ef8215080209fa831c0e30add365e09d85b084ff3c3426c806f09c21d743af86d70b8a1a6413f85b0842b278c4f789b110c6085409d80d7043a1cec05f88b30e6e2c1407d823b0086265a498c39303e61adc336893114c627744f982fb0756100470489c5067e365a704c81b070e1d74607c25d181d24c61c981f30d6e19b431389309bff38244da4aa787560bec1c34a89939a164c4e8493192622a244f7493192622a02544ced319c2338c4568b21225a22ac54288b31556249c4b189b1139208745448335080e2a9c498c6d712612a9e3ad86411b2a19145fa860f0efe02a4553831683e70e4c8319089072619ac336861503e5333e4218dc283e743740f9873b19a60d344da859f16b626da10ac34d136107ce18588ad116622ac58b8afb10322aac5428e792352442c4c18947142a2964180834d0802239c54083311b920c4410a87d903e6333c6ff8748999f29644558a81128e260c18091a9069a2a1447383110ff61b84456881915f610046e4890511662c141d283af05c6468c3cf8ccf230216fc4d38b5b1449442e609910a8c4f189c00551a99382345c4e151a39306251c4828a590d560c044738a8106221e7a844c3930cda418c86e8ce3115a22cc58b8afb155639e484489db13b2461e60989aea113458c8448a58a2c7345c88550898802422260cced314b6297c4e289dd13e60cfc609821d08023062386ce6b0e1942be598875c99873cd4386c5b50d260e72314c5c51e850e4e08086290d6e19b433586cb0d922c54384870d027a0e4c79a91631986425c5418aeb082a038c1f7840b002617746058fee99873cd409e90af032a102c2da8cc3002a13928c0c8ad11662bec5558747210d42be21e844103660dfa1c9d1630726425c73880dd07010e4e2e290af07262cc28b1c13d0b61423e8478aa0a2bf0bb416c5151902232c28a7c595113d0f4e3a6866d0dfe242c34c439399ca0e4c86d914e8723087460982f9155a3a0a080c66d0016040431b8b3f121645440fe81d70e9a1d5438a86ff0e2e0f4c037850309a2457c1f783910fce16c28afc39f05b2050c00951518cda04040058637167e08241548754a29f3ec44ed511f84120aa464b5015a02a06547cc51058d3209d47a15103892e115a83ec5b10b5e04f426a806e9f73132c2d74d91878a31f4867492d8bf210d42fd41019b220404335866d001624b431b81ff2206))) (q (ReplayFast.packedGroup 6 0xb8e4598aab11a6181444588ab150a1d4a010c1e30202001433e80211382289452e8cf705c6454a15acd650eba0ad415f823885c717148218a0306be0b8a821c53f0f321ddc76586eb0dda25f479dc1b10bfd1e6635d800b17450b8e4558a85115a2bec58f85e7144a24144a389830cfe104c7638047232e15cc666875d161e1e6403d8c950ba21cac171885e8f3322ac54288ad163e1e1c37388e7112a1cac171c465152100860f18101000a19f401089b7138e42f44db85c50a7e0b8c2d189931de63da2171c53f0bce256c48f88dd0c0a171439d88ad163e2f345d1817513663b2c36b88610eb905d639d88b31556020445b8795115a075457d8ec7008e21843d38a91161e200453d82e102ea107a023c6b1076e1d22010ccf7008e078c080867d069a451c82191b5115a2c7c6e388b31556234c302888b160a12b479d8a210b92172c3d587990ff60b8c2d480211fe208f279dc8b31556234c302888b11562a142cd8f3aa28f410c8a391b592de46862cd897aa28f22b458f8dc703aa22cc55588d30c0a222c59b88ab150a2bec8308a211e77218479d50618b92172c53d8a911f0316f41dc874a808f011c67b48378a7e1ddc7658ef30c021bac37681b1113d011e080867d0a7e078c30285c5000a22b44598b1f160a2aac5e680471746418441b9147141240fc1af8f80a28f3b2c36b8bc691a7086c37288d2a07f0fbc8718e6b072e314c1cc8275041634341934f818c0a17147c0903e9f9f22dc3ca88ad163e3f3a866c4f50c392c262d189ac906f2c2441b50618a7e3d241af836312ce3bcc4ab4f498136025c10e823c961322cc55580810bce2184587834d0c0a22cc555888b11562a145844ecb8a7e1ddc76586bd1c213b2e5bf806e9bcb09d40374ba38d76433241bc8ad03aa22cc5558081163e371c59b853f0c0a171441b8ba306be0d8c4fc8ef313392e8e3ae86d7161e25bc4598aab111614fc46a8a1d0b9e29ec548814b086e236c4fc87771c22468246dc8b70f2a22b457d83b91d961d2a46ac5c51f0120de30288b315563d220eacafb163e1abc0ea8eac808f18144598aab111622b458f8b37160a2c8433f8641008e277c515907f06b22e8c5fa8bbf11aa18843718a0909e6117c8a388db0b9e28e2023c60511662aac4458837008d222e01c80370c8520de45585e710c22c3c30288b31556020454284ad0b1200a44e8914719ca2c22014c605115a2c7c2328dc7166e22cc5558afb03d61a9c3108a910f3e1e8c22f88371d1e25e4014878290c318144598aab01021d640c088d30c7e00dc445464192be0d646f2404791662aac04088ad163e2cdc5908afb162e14fc30285c5095a273c499864d12de0d645df89290b02188435189e5008e1b5c3ac829313f21ddc7088f4283c7040433e8a5103c626fa31ec76b1d9d078e67b8a23116622ac5558a850c8240d4762863d03c62182762c6e51d79078e28881e28c7b1cac0c0817f0eba18f419c48618bce288c4a1897f10c1190651190350b8a14fc320835f06c6280477989a48c8325fc4a18a230bce19048308ec4a34301bc866c4d90a053ad616f8eb49d8b17147c08a308c8322cc55587590302190431f821b1117143443046a7877a3b120f1c50d043a1912002c1010cfa3f44353800514a6078c86691b31386468439d833b06c626a4539888b1ccd46ce4568b1f2363159c5e6c459179a002a8c3ca910a5616f40d085f0a19b270c52c8a531fa2289c8c38f0321992b4614e8ad0a30f33dc5138a61115a166c8c38a4aa32306e46775187930e252c4848b3b0ebe1d6c3728afb163e371c232806523662812032cec700c9078e0028a590202294c3538fd103c619f27e7cea711a11d4e1af8b0883c7078c67b89c283c7270c0f1834d0b8a1d4c52585c7146a22cc55589c31e92270c7c0c8ab150a22cc555821d0c860cdc24380eb0b053d263ac8bc683c70d3451388b3155602044558a851296261c0f18f3b961e2c22747c007042e119c321446588ca1abc30e4b09843a190c19b857d02fe46420f1ca271296261c3ac8fcf2361001635381010cfa00144e08a5103c63cec7478a5d16121d7a79dc8ad19ed3a3e482894713060c2c58f8afb1d4632f460b8b9b03d213c40ae878b10421e7c3ad875f0dbe0c4467a83ff077d078e5288fd119ee22b40f18a5d1d1e28948a98f038ed63cea747cce31e792c2636783ef21f62c2409e8dd195762cfa67bc34d0e75078e35285c5120a251c4c18b1f15f61eb47518cbd182e2e6c14a81e309e205743d3805d0f3e1fe44248abd158e1a3c370831104ce172c1d28a49088e280a55ec50b0891001635386d9000a2af43ad8cf70d9e2e544d94cf792b623744e38c590e760cec2f5887917660cac6f94c59915a22cc58f8afb15563a8c65e8c1717362eec0408df3052a13c40ae8e34957b0d3455e45eb963e2bec2f54abd8db24402419c50d0af211342334005820226fc36c86a71fa219f4002883306be0d8c50089a51fda29cc445cf450a02002a419c73b11662aac55e47539e06159a002c4ad144600141b189a50ea6304a3bec1b91f011d4e43f8aab102a22cc7a440059446250c4bf89010db23f4439d875b11662aac5dd86dd1b2a37cc28681810f5e20e4002848f2321001651180050b12119a353c1011fa220cc3a186a7130e252c4848a5314b2) (q (ReplayFast.packedGroup 6 0x11945e6ca7712c91ec62e2802113e6057c2e081d18b7e0e941fa867f1316253c4868b0f0eba1b940e8880f186d0d766e38a77008d074658f88191b8e1e9c54887f914f605ec1c581d10711057e4f983a50e96384c46140219cd62a8475885af1152137c13e90f3073a050c3d84005820219f400280211a420d744df815f0d461ae421b8a57226e275c1ac873b115a2bec53f8bf11402212c4f64ab584e640b2428c4e122050d76002802106ba1ae4853435d820219f400280211a4234740af86a30e121c2c21b8de3226e360c1ae89c114ba27644f78be51096280a1aec1010cfa44dc6c186a30c0a2144425835d1b4e2ad45e6485193922efc4d8484b827a330a3cec1650ad51906831806e87673cd4821435d86ba237448f895b138e26f44d985a9132629cc6d38ce50eb626bc4568b170dc61b941498afb03aa0ffc0238c9915250d76302854f095a35946c18da719ca1d6c45688b3116a22dc37186e5163e2bec5828aab10d21e5459b864111160d744ff89cb141207ac64c85811c721e721aec75f07de2c8458f86050cfe0ffc53d87ab0f7a21444258ded149e27d44ef907f177e2b9c1d984f305fe410c35a83a100ae0b7c10c835d019d37b65908afb163e07546e38a91230e0ee44ea874b03d6056c18d4d6594e6359403085698ad227fa6b2c605115a22cc58f8afb15562cdc4458b3b0ebe0fbc81f914703aa371c6b289ff12ce3f944f04d6599ce33144f54d1d820219f400280211a3a348635d84d90a7611d42814d1d8b8a057c35e85b119ef34342b54cc58b52265a2b4c5a913310b8e04c809b083d06ee1f7904282bf002c2b38020805316c46a5828322663ac438486ff0eee057c0c1800b235206ec884856901aa0102010c005020219f401080291382294451282e30c7a454a171c2e30a761e62171ca5d144a33145019153144a0b8c8cb4cc586be018467388ad13de2c7c57d8b210ebe0fbc82183a11cd61d243a589d9198a07ac3a9d1a30c4100a60108101000a19f40148753144618f481a48d59e6202523a9c63d0ea62352287c0110a1d1d4e31e86b900161d4a1d9c605177e0d7c03088ad163e2c841898adb15ce0ecc2798d1e900b1ae4088475397ea1d4c68e8ce713ca1d7c1f788048ea733dc3028061115a22cc58f8aab166e222c8da875297eb1ae441b47538ebe181435c87430cfe2fd43a9483789b214ec2814805a08620147d5411187be1d52014c0210202001433e80291446295c81a89bf0bce14fc3cc811114021ddc29f87991ac904464a1897f0cfe0d7c673873b0eb627b445688b70dc61b9457d8b210f2a3b1c3af83ef07fe29ec3d588510fa2410c1d08e6b0e921d2c4eb85bf0d66079c4b0831b0196069a014c0210202001433e8029136e271c85e89b70a7e1e6408889b31bda0b8e2d185d3106d04464db895b123e23742098f690e761d6c45686e30dca2bec02381e30ebd00a608891b505c604440108005005228ac4fc834d1a41379659d8cf50ebd34863ad86d71f3a24cc4788a210eb61b8c39d88ad15f6075458f8dc70ebe3f944f283ef1bca273c64c8d209fcb36bc67a4029869a00843ad86d7000a00a47cec06b1f3900a6080867d095a008408882e31f9e1cec3ad86e30b120014820875f07de18144598aab111622b458f8b3715f607546e380290b3627546f289eb19ea36b62e08dac9f9f166c4ff42e3822218140108101000a19f42568061115a22cc45a8b1f15f62aac4348b371116234c8da82e31456288402381d516761d7c1ff8a7b0f56212c8c342e388261de4030875b05c61b5c03686bb09b214ec74ecfe50e460b1434e4111869a04426b2c75b0dae430484d4111800a040433e853f0f32181401084ad0e7622b44598b1f15562cdc44588d31f9e174c2eb85d51aca04443ad8b3b0ebe455436b8a2b13f207546e387772136052c5488e9ca13710dc84d4de59e8a379454151618dda0bb42058ee30881455639d88b315561814445875b16761d7c36b83ef0b1227ec7b0877705da3b8c2208a3900523d144e84d6592de16244b941118e76339c4598aab11a6181444588ad163e2cdc6b28a2b143a27940ea8dc7039e1d6c3af86d707de0ffc53d8a91029610dc03782750222392a6b2c73b05c7104c30288b31556222c4568b1f166e19fc3af8d651b8e0b8a7e7c1010e7622cc58280050cfa14fc3cc80211e923f3c8aa89f916de3b2a8aac73b0a7e1e643ad86d71d9628248b0875f07de2cec30288b31556222c29f8799095a15cc0148cb91396451e7359043873237961cb813d1bc93f3e39d8ce711662aac4698605111622b458f8b370a7e1e647e78a2b13ca07546e3875b16761d7c36b83ef07fe29ec548814b086e01bc6a98e4b04ea051454788c09f9f104c302873b11662aac44588ad163e2cdc29f87990cfe410c6e382e31f9d410e39d853f0f32359620988b31556234c302888b115a2c7c59b867f16761d7c0f182e3a07e2fd44ef41e395f607540324021800a078c010863d22aa18f417188d5a17a26da171c34d0e7618f41718d1d0b8a23541f783f513ca20147a148d59442171c50e860511a90b8e31e91a105c533de2cd8cf68ea7166c3a989d485c718f435c859b05c633de36789fe85c7166c4598aab0c0a222c4568b1f166e1d0c33f8bf513aa166c3a98b0f05c51d4e1fa8b3f13d5) (ReplayFast.packedGroup 6 0x1c2c38485c50202001433c889d0b6216bc0b088a39b1215ba44ec5c5071717e447b40298052002c2e2838b0b6216bc26c893090a338e43cf415f9532057c009462980363d8a1c5c0050cf200a447b800b0b8a05f40378d970b8a3ac4005817d00de19e41c5817590a22a6488481ab0505057e376910882831ddc5a540298052171408080050cf20504509905d0cf2284c0a38de68283429c0a0414780da16c4758914120a50506002867911ee00140a0867923090506014800502ea01a42e281470b6244cc0a0862921ad051e2e28eb10bce0bc4034815f0eee051c6a98a990e021bb42ff81b10025051e04381470b61057e11a83e510b2057c44e4897939a167c4e7485983ea09cc15741758b8a3ac42f382f10402093c42581751aa6214637f87010bf1093e10082f100d201b41b287771e8a093c295913b065241d4073484b8b6244cc0a080110c533c9c8834175846a00ec45d889d118200c44298823007e35440ba452b86e206e4222424f8eee06c45a540298b8a00a4125c6bd1e8509260b385fe8053171408080050cf200a4509905d1e8601b41e89141154244cc124889681cb13647394029800a19e401480e5218e17147a1802104ea01b412581f51aa64444794824e849717141e88aa122c903962a785c507a219e42f385b122662a847a1813d02860a140108249113a00c441188a3114a214c45c80e511760d54588852a81cb00841788275001605f43bb83c51e52092c22281b901c914ae3028a7f06aa2e2c357873b1b6e22cc46d8aab0eb206041fe863f16a214343c34029800a19e401488f688cf0fbc1cf43d189c22a64879908083a33bf40374029800a19e465f800b0b8a001433c802903a23d0a1c5c8a50b3e23020e8c17d0bce171411a827505e22a3c0e88aa102be07d46a981dd049f1b5c1098a6f1f1d0926879801283a33cd421982af1d4a07d42cf88a48053002c014817d8a7a2e8a014c0290492093c738402187960bc4010415f914600c44118853117222ec460835502e900a67358f43004309d410082ae800b00a401086b9000a05f2014c00507a2437400283d10202008437c8a5514b619f421b86bb198e052c4f989c50b8a057c89b80291b05057e2e289f314c618144c5894f121a12b4514815f149a171c2e485cb19862f3467a838a82bf17144f98ecb140e07440af43d1800a298c08089c514aa34840028a6300421a8c4e2810114aa296c35e84370d760f4489b89dd10962f4c5808a0687a3040433e8a5b14aa2714531862902961a8c302898b129e24342568a2907a229344b285b919862f3446188c7152221ec434884d11a62cec29543d18202296c52a89c50c5204f47a185d30e1a212c4ee81eb14c6281c1ae90571ba62a320beceb71ae5008601086cf000a296c0be8a5f0db242ba0bec021001600140808a5b0cfa2fd4233817d1a221d54503856f02d2339c03783d113e505f601086cf000a040433e8a5b0042119c5038b6f000a0084080867d00162fd408889dd07061d0c4e28dd314aa07ac5038a2914b62cc40be821d05f232c44078b211073158418b44678016159c52a8a290d9e171431e8fc90016214452685cb0b92171c4e2898b129e12b4503885913e6181410e8c3716ce0c0440788130dca20bc55587af0a8a2cb441c846690b33d0c1e882751d4a22a46298d53073a050c249402180160014010856710b134867f585c514b6297c36c8fb91a3b21e460948599452040452a8a6310b22712650d0f917a52166486894f1316296c52f86a50c0a304c43c8b1f15f6003465e8465182e117c2e08858960329dc53f4021a14e00820ddcb3d1ee222a2010c00500420404005867d194206ec6c189f31a42384c5338851115220de0a28aa116020e7c2ef827b002114ae53d852b005e17c20ddc021020219f40028a5b106e32843af81bb080227ca0ddc53f0f323cd40dd875e9943040400289c51a3a2952546ca2914c618144c5894f121a28dc2a18de30c0a2a3459d8064951b201c6af8e3b109e0c6c22f82ff151920de5148a630016295430289c50b8a37b45268d831f92330c5e685c90b9627cc42888371aca328455088a91c2739cc62984d91e6935964ee81eb1316253c4868a0720ae374c0328d6510e2201c2ad831a9bdb17144e28a550a7e1e6468e87771d961bac3768f3b1f3134764ee81eb14c6415c6e98d1c9bc716fc2328a77207135961ae81eb0c0a0194403887b1abe213c18d88d308be0bfc0668f1680cb230c14983fd00c93476503898b129e24345988bd90f63201c14940218016159c01044918dc6124431f4021800a040452a8a5b0cfa1ec468e89f31966001452d810114aa27145318a290cfa18143d88021149a2f3468e89f31986262c4a7890d095a17142e385c90b9610041c5c60507161b943ae438b94f61ebc41c838a979b371c3588bcc87171fcc33f8a911b5e0ebc46188bd0b6221ec40b812b1d1e09a41c54d1d878634848a38a83072e136468e814304f62a6400a4d2195323286205840d1f3120de375853509363282010c53f00421ddc4f988370bae17547cc86ed21b120de29f879920b63b2a3d8c9c5140e1ec441b8b6f99ce27ca41bc0211f86451c03684d90a762dbc3bc8e9c804314fc3cc91470042175480a47b1801620dc3d84d1d9ce6051445447b194c61ec45144cc38d5e)))) (q (q (ReplayFast.packedGroup 6 0x23da022c029063a01141e286b900160e5446a43c593e6339c6b9439589b2140c38a874c863b011401485c50d723ac42d885af09b2137c76786ff21e2057c7cc88a90276441c037404580520114002427987460d5420c40458d72002c33c8044828f28342e38a10808b18f41e94029805201147f580050cf200a40228147231a06ec2c981e2849f055c4ac41e398e228d20ddcc71142d051e0228029000a19e40a38101049e431c080824f0eb61b647ac4147a1da32fa022c045005206ec6634045808a04040028679028e284c82e8a13049e40ca0a3c147037600a40028679196643a20a3c1bb0052078c0a3424f9b16452a0f1c5930b56078c65989e683c7174c66090b3197106ee0228101000a19e42b3800b1b12396c21b4147805200140a386791966278a0a3c005008a051c33c8a150c0a0e4c8d9873a828f00840a386bb214d051e8a381d100de0e54831870d0015011601480050cf201143ad875f0dae331c5148a19214628a450c83ef0b42161c4d58a37106e174c59881bb0e163bca022c0290202001433c8045197e051c6f48cbf230a19fc0f18b3b0b3e24cc4b788f113ca273c127827f0e75093e17d83ab115a2bec590881903aa2fbc1d6875f1b8633d43f9815b02a60c64106c1e52261078e476892f12d6278c50589cd03c60e4c39d41e3915a2bec0ea83ad0d4e37920a3c6791bd219e48c2867911ee181433c82350bce05d42428797115a22cc45b8b1f15f60754555879501022cec3af8147166e222c2cf896f0866273c4fc8e39076a0d545c583ff1b6e01fc0ab8f74828f282c4e683ef12d624bc4768afb1c72078c1d989f6808b001433c88f7028e0114014800502ea1d7c1f781ef0b3e41ba0a3c0450052001433c89e3028e05d4673875f13ee0fbc0f7c2f506ca1ddc7a2843c82eb14f43cc41479fc6282a033c8f70ba6302a022c005004200a43ad875f0dae0fbc8a3806b1f3d00a608080050cf200a44a7898b14b6295450c8a630c0a011452f86a50db2019c514814713ba05d44f9820d17e2118422d88c3118a21ec443908b0d121d742868ccf099905d652f817d14b61b643028a191316253c486838310c221e48458bb30eba143415f818100fe1eac3fc817482fb20ac53b8e3882eb1a9415c8ac30d160ef4442879f10e22eba0a3ca5b0db244b452d86d90b8a1d741f78aa1028e16c483e90f50b5e15bc0a188a914e6343402684d10639051e036820117c62cc2033ca5b14be1b6452a8a630d4a262c4a784630b3230947f78cbd1daa14340c0886d0f0e2b3c15f8bb2808b00a453185c5000a011403389dd02ea27cc17d81470b623ac42d7812b09b2137c037813702763e6445486ed05d609e48ab815f07de1a8c7bc414793e6277452d85c5050a1af40a38a4d02fa22f440b84011502303c553417d93e6262c4a7890d215616ec0f7417593ba298c4c5894f121a17147a186bd05e2002c1e8817d07420f1417c8a071662413c149880717ee0c52033c0450b8a001433c810100ce16bc87284d90c81019e00285c5008a019c33c86bd028e002c864412d8b761abc3a3406780423d0a022c02914c6040452a8a5b0c0a001433c8a19046a28a423184a502ea27740228e390d623942022c90d129e262c2cc89f305f60eac231867f0c0a093c46188bd10e220f44278817175e2b342a385430a8a07943bf87890f061e6c426885f0ff21e8c0339131025a16842e88045091612c2127c9f305f60eac23186050e9616fc127862110da21d4416880b0ab20c62127c98b0d4e24343cf87f105f60eac33f8605129e17140f28979109e206c6b7913082eb00a451480050cf228642e28599149a16cc01480050cf2286451484a50b3229342e2824f0c52002c0ba424f805212942e280050cf201a41278fc90b6216bc463cec910972b742c1424f800a17144f98eb1049e281c42588a91aa61b5c5fe44a5805228a40028679143217142cc8a4d094a16ce384870b0bf112967a180050cf209d450c8587094a28da010c6bd004107be2e485cb1b5e3f943cf90cb0eb905f613a8ea510b222a20bac17d00de05d46cb88a8805307bc01481010b66159c00585010da916ce08085c5000a19e403680690ace002c4818df51b121c2c00d90910b6635b480548bb879643521d6c6b10759218657d8b1f0a9e17143528fb919ae1b6436f8983128e3bfc50a438b9bbe285a0f7c101000a19e46f485c5000a19e40f787090e160e2a0f7c101005217140028679001607bc45d8861230922ee47b91811e2622764fb859f13f121867e88861115a2c7c44e86a519ae2e3c4b58c59142922762cf8a1683df22ec8c288f71fa2179c0f78797115a22cc4638b1f15f62aac498861f19ae2fc43a4830f13e227944938963173a27ba0f7c5e705e201b414281ef221638747898401203e1ddc7a2852a83df0c2c7e88235115a22740f78861944a289c4b788f118b107be4568b1f03de335c5c7896b142a316450b41ef8b8222b458f846511662aac40c86a50e8a261c4848a59142e27c43cf87a310c2020456687f10fba382c0f78307070d22ee64d9185050a3f4445d8797115a2c7c57d889d118e24c43a4861f19ae18740ae830d09e220bc2ab896f1b6d24c6352903a918f27644ed89cf12be21846f948bb80d217141e5820115423eda44ecafb182e40ea014c029086e) (q (ReplayFast.packedGroup 6 0x162c4cc4f73909e0a4a031c73300c52ea61498811175135561a980cb013f3554149406380c627ac5278a49148e181404f89ff074a288451785430b6204ac1809047188d3d8e180882f101e344a031c73300c53d1e154806e80c7018c04f8f471ec6449a7a3c09f1e8e16c409590511ad23dc61d28b071bf6311a7b1c5b91d972d844fc409f9d523d8c19d837306ea3b2c5278a4713d627544de90071252100404f4f638ee63c2a754c7731d51039e05d816101cd3d1e4f28f29943a27e42e38ce69e2f27fc5ca8a4a9e1700343a04bc387562f0a765cecb1b063c2a765cd8313c93aa60068e0d86d21d02006c00d049215ac2d8856702c2002c361917c8493001439980050cea09220a3c14713cd092600680050eca21bc70682490e9938ee2c28a469c2716144ff4cf58b0a2922667ca2522ea2922467cf61002642a22b1c5631425228616982328f6321ec71d904c8307018c52741478b0a27aa006c005001a051c0c187331fb2445a2d3c9d91306251c48289c113de280c87d917306a21ec20a3c005001a19d450a8a250e66161c519400d800a00344fa814703061ccc51c8b6b149d051e0068a2b000a19a452b86050cea286c4fa81470cee169c0ba87331472150c46788a11abd233e4ef907f05f63c5a2d3c00d1456001433a8ea8830b03841b78184801b001433a800d0e66060c2d38a1113c62dac50645a7801a060c8068005001a060c33b8d8316b6233c2d38a2e955b16544c948cf8b2a2dac4d1400d800a19d43998669001a284c51185638b0e28c2244c9b913f627441a882fb17850d5e478896f126626dc4e789f912320d441fa87b0801b001433a8733213e001433b81471d9619d439983570c0a00345058a0d1c66150c67a880e801b18142b189b912e624dc50e89fb08c60c045568c37208a122440786af163e2bec0068acd1d8e233a2b1c6050b0e384a1abc0050cea1ccc84f8605000a19d439981750cee22841ab89b51416333c4e6886d117a200c17d83ab03d62fbc2b183189e4f26dc7f889cf0c9a462c4ce4eff8ee219d433b804f06ea06e409386011d0e06448ae43578c0a19dc8598eff137228744cf89d105f60eac1ab8bc29e2f20b44368acc914318143b8804f06d23d1465d88a1133626d45058a0d01e2150c180821d1cc23baa450ceff1142287277fc58720d532ee0dc81271d0e064421f403f83ae00fa34ac58713c506ee86886d921f9051e00286751976051c5248a150e6645ba0a3ccbb000a19d47eb80050cea32ec39981470d2a001433a8cbb0e66051c36c8eff21f9051e0a381ba9dff1b6400286690cee32ec76a8733215a1b646c183690bd621e45fd904c9dab460c4f64ecb8e7a0012754ca1b0b32293a39ec6750e793a267478bfc9bdb118c7fb4ca193ca289c51189b7139e1a946504cbb800a19dc33486750e66060c65d8a33141a28e451a8a1d14623adc2318cbd10da2b3c8264cbb99763aa20c1c5b10506060c2b54cbb9fa23b546f68e8921ce2d4443c8aab163e32ec77e854308c63b2c3eb4efd8802279276acfd11bda1d72744c9b5142e282c4f185431d12304a765c30113d937b67478e9d21c21b642a1848d1bda270a75bc6d914693aa65128ea58b0e285274ec6d9142d3a3e36c8a269c77204443d8e3a9abf27d450d89c71abe2822739cf610026004400a88a50b0e230271ec1870c0138ee5a88e329c2727e45058d5f136d382629e8f449beb0cfc4ee4ded8602361e6c38b9e9bcf0c041d28eb907e23dda6a7cd4f146d379652c8a05186e270a6f1c16300dd377e27890cc9ba7275c30289d8951706d42fd43e995160a7c1f44d97830e06440934d7386ca07dc1944d6f86ca38926b6c2ef0875359661b8a5a9abf1234556cc37155a2e7a6a8c6b72209060e0c1900e9a9b27947f88cdc8c4f189c2b34d238a02159a3c4c3cb0f11348621b8a9899eb0c044174ce386b224a2197c643065e20b2667ca0b141a27342a185b28ac7158c3104cc3836e17fa660c3710885326e7d0874884231384108403d81f600f262cc171034d309687b856e97eb0f6474c4be38ad6159c6828f8a97a72f8c5e9899c97c7168c2cd89a297a716a42d18a2097472e544d44b9d859a076c1194b6f90f62eca59bc59b13f12c067e789f8951b273c4acc58913a124c63618754920f27ac2cd89e491db0fd41d182fb1c11232e1b580dd036a323a454c20100dd0c3657d8749061a241a43bc3ef10ed21861128f7284a3232c128485f86862e5a426c27d03b920f6611874c906f02bc067479992f23df43bd47978d7603923c4c27103f63d1a38ac27507391c36162872284931c2c1248aba8df306546a6464185f218140f5833f1826019c43c45d1859e0e622d9c2fb1059121626884850a05129617686ed1dc5121637c852687a31d44767874d1576308c0b18f88863b005471e41019e6a102c2204067963e2c84691882e808b005c073402986ca0804128400580520114033800507a242ec2b3400580ce001433c81010729019e014804500ce4154002867900ce2864514831d21450f4e3f882b8863b3cb40144067808a00a4002831d0b8a19e41e980671a2212d21e9c67900ce0f466718d6a878b167c4b7431d800a19e401483c5008a0c740808ea90acd0f1647b876b18850c760148101000a19e418e83959b1616ba18ec6791e5a) (ReplayFast.packedGroup 6 0x21bc024867b19b6178c0c981890a592296008801500262292607c013118123b63b28e168c5319dc38f44ab85de080c70c424984923d7c0068a29146e1ddc2c38a190efa3172124cf5f0492003451b8a290ed6161c6a58a188493003452d8c7f0c1a297c3028a550c22183c53189f3140e0e8c17d8a29129e262c48686b7049223b440384ab0b7e17047b844ab87ea2ff46078efe84931adc00689f304923d7c47688071452262c486894f091226ac71582fb06160a1456d8629138a12ac5938ca38a7e328a7b8c79f0f461dec3ee80c7062a0c641a881f098ff00344f98a63140e0e8c7af82fb146e28a42a18a5b049220b43eb88bd10062aac5c489ab160e157c2c383150632286419d835103be271402482570426190c29f8c7e9ebf0034533430d804a0c326aac3b51aa91e8637087a09e5301248874eff86163bfa54bc2f9152d3c5e2f3800097071dbc74c8b8307b53c2e19980f501e63e8a685c09b1a153bfe17d908c9dc73bfc5d54eb18136430a1c8c35107211cfe205873e8bef17dc77144a58bee1292471c06d11c51b7630686dc982b0bec60a402985de00a2667c2fb204d2af62098cce89d313a455e4ea98616413a47fc7392051137604884dc889313a422448cd8ede2332229c45311fd38661b88e189d13026404d84209cbf1afc318476187fa1b943b04e2b8d6e2a626f2c0ab226123ce35f862f11e618c26e2ca1d13f20d5c4ce4d5f840e18c2696c5851e2d146e28d84c698871c9c6558540801b00343b28c4299ff16444ca45a78b4e27922d9c3150b66200a636cc6d14390036399800c990b2c1c0158dc49857018c102825b04ae0ba41194955986e26f20a3c7750e81018e0ff8e5e801b051c754814700c600344aa8bab1f9a00345d58ed3194a30ac50e89e713a2267c20083ab01960d0418a8803150a18cc6424ca597561adc5938a990c5e14fc72a86331ebd30ae0068bab1e1600345d58ed3175230ac4ec89a70756100454b4c2b801a2eac5d48ed31d620eac2a1800d17561dd42008a971352376c40787410c660cec6528992952f032c1a08a9697533b4c51288f112de24cc4e78efd144e3a3c4ce83ab0cca0d044078b211032376c7158ad5154e15243b181c704c617342e78a7c92ab051c0068bb70c66360c4cb89e50b3a27aa467c5c718e11ec600a88ce828f00340a387b112aa28e43b88c671e1a3f4c50d4955828e1dc43d889df147228ac52e8063001a319c4aa8b2799fe375a4aaca09067a27d41d1854314c230ac30689ad18d2357a3d8c063028e2ea4006877118ce34b4786900522d62c9c4aa8e4f102244a474485430f620c047d34b27840a0db472f47b192aa393c4088b271bca1cac36c87b09c9f0fd41d288291186106475c875d05b61a8c7274f0d86de1d02785c9970b162792758c58b13292f6631881df17b13a267448a249753051c5d480629baf1adc317863120f6375a615c2fb1712200c403882d0c1a437c8524ba9801a319c3b88ed31e1630ac4f78905128e260c5128a0313b23e841f88d55067a0a4c5d489a7100e03ac18a80c11d613c2e7698a1d13ce23d44b9893713f627447d083f11aaa0cf4149899f10223214634c3770e8130ae63485b118363e547588c2b1eea27e2758c7710e820ddc0278121036a35a658a91450c5d30ae6678c2a89130fd42444c698d6e33fc634862f0c6211f44858a8e999f3ddc1a3899498573b4c61589e513923afc4cb4c2b9f42333c1f8854311b20d5c4078b211bb62e244ed48d9932a236448d8957135230ac1494ccf91e225bc49989cf224226740788ba8828f060c667814710dd34b635b862f0c6241ec10381ff1e1933fe35b862f0c6241ec10181f91e192f0e83d862e964f2044427860d1bc923ce83d81bba23a23cc34f4147964e051c006806303762c9c68d836f1e2a16c40958bc313fe26f41d28c47224a30da5e1cd690b723dc2593cbc313c906ee8b48063001a360c68d83770092320c0dd86b71d622a6431884ab0406131c382871b0d322c9c6bd4c2b8c1a213a5e1cf29144107060b581870381018e3998062848b1dd46a54063848a28ac0318a3918ce41ca5d4c301067a2ea25d5c77519fd12261d282fb1aa90d5e18083471755091603187711e160cec1ab82451a960da41b983750e6634b47698a9d091212ec4f34a9d897628ca244c605097628344e88bc31371091639980631e160d5c19d848913de27b44f086050b4e0dbc1bb8c6713923b4c4d8824513c5169e4f3858b132d12260318f0b06ae0cec2448a51140628cc1f883010a8630ac54e89a706de0ddc2d34c2b874a203c4088afb105e30ac84487488913018c785835706761224480894312fe28041f88d2d06de0ddc4eb89bf186e3df640882929a5b28c42c589a48913018c78583570c0a34b44fd83a51efa0dbc1bb8c67091228327bec99f18ce16845064d2d8c0a0d5c2a18d2d06de0ddc769882f101e319c2c38e329a5b12ec633c7711a950d5e3b88a2514460d5c6a5836906e60dd47698a0b1e4e319a1abc73313ca1dc42f383571a9634b21abca2313ca0dbc1bb83569e17018c3b88f0a9ef318144078813105e2aac2a4854b09222cb46208aa89eef0cf41a089989a5b2894478896f144627e44ce91211416287430283a506020d1c54e880f163e2bec40c8baf160e372469683889eeb))) (q (ReplayFast.packedGroup 6 0x19dc6b4862909fe38ec726839f04f63992734cf61097614b254bc01d0ee219dc634804d152e0bac734836d04b2096c112820115423eda734ca9705d6023400e87710cee31a402681d11e5a39a42498f970c5213fc12a82ab1e861b52734ca97003a1dc433b8c69009a3cb417586771ad218a427f85b11c7704f40378d1b1cd135a6046809105a2351c1cf839704aa04f48504a97803a1dc433b8a971aab0db43a04a97803a1dc433b8c691e5a2a5c7218d0f8a6e3f3a5bacd1b072d2a5e7ca801c91c712ec47a8973126e27ec4e88d55133d236651c8a2b13be2a5c4d641ab8206065c0d58e4c83a300743b886691ad217542eb88d91a1e3e8c7d588e309260b241678b330e3e1b2c0e848e39c7604f40738b1511c601bc29e8b75166538ee1cc839f1cd60b145994dd785921c92687c8d9003a35a42eb85d50cd21dc47868dd71ce638ec24982c916661c7c58a813d0b6a41ec272801b1a1d38ee7968e3b027a2a548508c969c770e7c13b85b520f6343a46cc01d1ad2175c2ea86691e5a1dc4634804d1c76390c1758b331d7e04f47cd801d1e5a35a42eb85d50ee219a4634804d1c76390c7e982eb0b8a3f647b784931f2e18a412c86a311b13dbe00e8f2d1ad217143b8866918d2013471d85d70baa390c7e98fd905d62ccc75f813d1fae1a8c1cf82cd04b2236619d88d90e561cb47b788f112de24cc4fc8e4f139d3dbe17c89950b16274246ccfd911b22d744fc48d991b227447b7899e91b33dd42a183fb0b1623644d34fd994120fec82f4fd78ee218a4168839e9fa71adc8794ad785362b5a7e7c5ff236e16c27e6caa104ee09b47dbd07d01113eae334877106f135a633485b1027a35a275fc2eb0cd22c5403786290406351c12a4e4392da390c7b0852d113e3afc6c74fa785ca04027d1cf61229e2292338cbab06ea06e47438671009d3e861ba81b91d0d32ee3ba837519753e6e1d085d089f73e6c31784fb00dd301e17c8c069f3b00bc20d4f9b8c6a0aac3174f95828607ca2b1c56302862a8462d80868ac7023404785629d1f3a3c5124a939212252c4c38a929f1324044a1897f15252f261a08bc8995308cc12c495593d625544ff45d18ba20e7246bc4e119521bb446b4f738e4e1c7416582f69ebf285474e8b669e1328ac52b8a1b08c63f7a765c6a513b53a36175825896b32d645d94d5585f23552738c555062938ee338836d058d384e31f8a509a930cf41a289ae9a5b280c4e589b30c8228125cbc33d172d0076399801c9a370ab41f6486f9a921d2a00ec86f1a3600748ce4d1b803a346c5128a211d1e2ee268dcd1b14063f645ae4d1b803a34b2369c3050f050076369801d1a361e5e13e8e2b1f361bac0098143073a1e5c7354d1b8da600747158e13028a423c68d80d301f202fa709c6d3003a38ac70990689c571bb413d8f9a9c27138400e86d30f1e00542078d2100d6451a695cf01081d312e3648c4a909b07fc4264cf580d2081c54a4c8b9cd601bc09e8aea830739ac7388323040e037403740e58c6e002c318401d991627444fd8a33030600748938a3917160ed4461880716ce3adc33480e4803b322c0c189fb14661b4c1fd801d1be628d200ec6bf194e084400e8f309917322c67a81830da6384c71d86d70cd21b6452586b71c5618c487986970d320c7414e81431a563e7c16e841503263fa2709cc8b16ce384a71dc585191535c63348bce994b04f41cf4bd985f20cf46b88e4e81cb1adc5ec401d89b20394746801c8ac7138484041838da6060c3b28d6a8307158c0c18ca511ea25cc49b91271d962872652ce3b19493b2e5198a2f13f628c45c58605118620442ce82f907f60cf47278c9306661d7458780b319d938ee71d8cf50a8618142c288fd127e25ec72789fe9d4b1d7c3ad83ef0dae2cf2727c2f907f60cf47b94d2b89c209f40434ca5943a322e7658a208acb15944e789d1001a17542eb8c45194a12ea2b2c69513c215940064ba98cea017e3b8853f0e82017c5f446d38da6299a163c20500c6095e12d8257058e08ca593cf450642081c7a5456393a2158c4e746d3a2d21a5688d800c8ac716144ea42498b8a339a0c4c2490312175c2ea86950ac627bc78486050c1a27b44f889e506163e247ca45638baa175c6958563144a28cc6528ea48ac71b4c18586050c1a2ea4652830b188a158c3348b270c910dce1b98c8a9a5734ac3b388ed1d9e3f42695c5c51ebe1714695830b0c0a18347278f958ac619a459390709c9f17142ea85d70c1a0c2c3b886750e82393c12386b719ce2812123c7710cea1d0429f8b770e4e18c400982a3048e0822727c33b0c0a1cac52b8a011c9e20446b8cd711d053e2635b8b769ebf339c5014eff8cee31a234ac249031217542eb8eff13ce40047848f5f13ca279c65286949ebf27941858f5f0ece1d343a882ad07c6059c34a87671ca53d7e34a89e113ea0c2c5bb86a314fe230c769884e86f30de43a04effa2360922652cc450cea328629f863318ff012c5f44c45975606e41ba8c0f18fd2ea62968a2b143a31145118669194a2eac5d44c458c2a31148368bab03720dd463fc677009e3a1a622c2ed0cea315431986ed19412dde3b886750a7e2dda314c2eb0c510626124818922d11b4e3698c451fa1062668d830b0312360a437cd1b10de303e1ba812e8a5b004400a8c0e8313) (q (ReplayFast.packedGroup 6 0x12412a4c638cc20012622c8ad1b4d1a560c48694981b01245f44bcb94ae2cbc52e4ba986fa094a537cea914de27725bac343069e26525acc11909812d461b88c7a963329843038a56885f10bc21a8e8695ef09347a14ab9840e34f2559c5a511492aa61fc8aa8917f0bbc45f4aa185e2080412d4a9d83fa18c254bc0e10651282e52c8a35142e44ac4e1493586d63c521f5c43f07d6110a48bca5713be2efc4e3424385de10ec12182ae91c7339469948d9877a36da3d8c1ad18191e7652f8a550d4a298a34aca57205e4452338c499097d19467c585668c9f08a432a45658aca3a1a324ca47134a164451846298022005401d45658f3a06fa2b1c99913fe16444fd4533914a163418e452d86662c647b544a7891a08741a580f117962e7a214c3fb14110dce398800c85bb2eac3ba84c706e6012a126c2750d7a1a62125c6510e410916048808f217216ba0c4c2f913ad017e74e8a14803b1dc477f400d8e66002e00e87390016017c0c4800d0aca17545d4405f803a002c02f8c0f0cea32842ea8244848f175429985f882071dd41b98bab18fd017e00e800b0ee219d429f82470206017c2ea8c66848f092c2eb8e3c8207040c00e800b0cea1dc43a08f2d0a7e091c63385d50bae2fa416e86751906093472187250e4e0b4454b42478ee2319c2ea85d7048e2c5409e8e5302ce0e62081c01d001619d43b8853f0206319c2eb824b8926375c2074103803a002c33a87710e823cb429f810318ce17545f4824b05bb0de408e8e52849719d4641824d1c861bb439241ab8c1a1a2a081c5d70ac5002e0058695213d002e00e81ab001631941e183690646040c12580e7073a18cc568424b975632ec33b804e82071dc41b48103081a0f0c632867103fe081c0738aeb0b6a41ec6b8410387862a0c21f81b901cd002e0d5801d1e5a0e0c3b88103081a102c3148633009e3c2463e852d16ea129c16e86eb0496002c21442dd85ba2acc3244629803a1dc433486710f62175455c84298a6e175439284290bfd040e00e8f2d0356040c0468c450c5218cc46c84a70c9e1b5c37682dd9fa20b744718a9d1bda21b45678b512099193e0d581030c520074319808d188a3cb425388d905da1dc448b89350d46193c5598aa11416084c12e82d895671b6454e4aa185ba3f4455088e3153a2d646f64aa194b228d476b8a52926b0bb4809853d1e6a04042fa8fcd072d18a6176801d0ee219a43148b3305a224d2253c9cf05f2129a505cfd114160b74442868b1fa21a94471ca3114a2275c2a182f915ed040e00e8103035618cc0278c7d16ea238c55c852c9417346c16e44859462284c528912b137d0b7624289cc82eb31d458a4103803a3cb40d586290c66013c636817518fa2dd4550810318c614b40058e6515660b7449a44a7943a28945058f271445121650a8a17142619044da42dd80da0b72005c5370ee23664005907d0bfe129c0db848500dd31f677185d71f4105d60ba83b298db00743148f2d0ee22eac5ba8aa118da040c631852d0a6e1c9438e82f30daa0b7683e84d105b931b65ba85630a5a14dc125871c96eb17542eb852c8c5300743b886690c6618a429e8f3516ea325c6834b758a7a3cd458a8713036e04f4477816a8c531c74254cb1503a306dc30141ab83a206ac7158d0f2336161c8ce41d1835618a400e8f2d03a20e0c25486d70dda327c78444a989523f145ba4ac984f62b225bac4a90b8a06ac458891784f6245c34c4a979cca2dd248bcca5086d12a60d58629003a3cb40e883830ee231b425483ef059e3c2448b870b0d32343c8cd8fcb1a362a5c69688290d621a943578d4905c62c3c484894b00ca276a48bc3ef18fa3bda254cc6d035602442548629003a07445508d690e3214f481b891701223f3416c822f003613942d74d1b90e221ec6f68ff498db06ac314801d1e5a07441c187711e1231b41f782c90e3e31f6351824b1a1e466c54bcfd1152e118c7fc8d2d118629fc77d875c98db00746b4853d1e5a1dc47e685b1027a01bc173871f05b2346c63e822e922f2cf448b8088835700740d58c6d1ad214f429b8f95081e00444b68015002625f48a383fb1be6229a6b4c7710bf106ae00e81ab1f2a103a54bca31140224044a1897f13ae150c72741ab803a3cb40e8862918da0e0c0d586d711c63c2454b86eb193f343c8cd8fcb1bda21b45678587209906ae00e8f2d03a218a40d58ad7193d34ae86d83fb1e6d0e461c88d8e993f007464f85371ce5327e00e8c6d0ee21c8c1258e651a362acc1cb43918a1e25b400a839112f92ace64f8ab30036004c16ec4a71f7506ae00e8f2d18da2a8416e8143035600740d782829a1f3d7c4fb4c6d8baa175c73942dd9a5600743b882dd1e1a18a40e88f2d15422b5c63688e31a1e3e8a636c4ff0e3e39ac8a386d51cca0aac8b348d99456286c2d089ac8a5b227c45285a10a590b76314801d0ee2236416e840e91b3236456bcad705ed236655088d90dae238c54b85370bf12a5e5b3896c91c7023c2b186f691b30a9c38f85370b62050c09e850f12da0054009897d1b1e10dc1c8c391114d18a600e87710cee355400e8f2d0ee219dc6348a970baa175c73482eb009a07446b483ef09263e5c167862909fe095435182ab00de04f41ce83a111b227e451589cf18da304246cc8e311b135a6796877105d6) (ReplayFast.packedGroup 6 0x2c2e79a840d088125f637886ef002125b610e8c3890a729ec3c68a911136075437345a78b4e214c4d045a781f20be4397880b0b4e0e8c60389a090a7162c4298d609283319c5d4457b950a32cc2bd8cfa8077012401d422d83ae08b249ac1af0bf503ee24b80fa917319cc49a48a5806a00dc05042c38eb60b0c3af489f86e22c2a0a3c369028d16862d08a0e90a71d9c767482393fa36ec4dd45338122103a045c5670ad61404686408986e61ccc29940878116022404380108a6733a450f450f8d5a0eec3a443918b7e0a66355874681270c5c18981590532024a1a9c34d043a2faa18ecb3b0dc6143432241bf8e5a1ca45e387590ed101061aa8292807714fc33c84c680630bd433c8c54802b19d4398856480270be41a940118062010444f8011002600541d987331ec200ec6078fa10a6500c61d987331ec225b40188b61063900c61d981bf0082227c1b78d8f05f20ddc287833b12da0fec0088013002a214c41180310ee21cc44be8391043a0cc440882931d9e22e20dfc96d0082227c1d98941002a004c008803b18c21cc4093812501c230b40b288b9037e1dac00e8ecf072101060088013002a0ecc3998f61008200ec2ca8591114a230418e4c2d92820054009801110a600ec411803118c2049407080c11b1e2ace1fd833d05f2027a4a0c3b30e62003461648c18cea395a453c0df036a04821d9cf9907661cd455943b3914e3e641d980150026004445285a5063a3e1c74b8f2e87673e6400980150022010401d84c5098e14fc18e89410b363cbc39a88c112fa11e41d94ab380260054008804100763e1c4a0853f0cc2131a3bacbab0eea383468248a7800a30b2431c06904ea21f2314c5490c2620ba1d9c31d1f32178455980150026004402086290b8a31c465988a710c62d743af896d07de38bc23a83b28e37121c2c145658092320c1bb8565011e02345f4871b1af632ec12d4cd9893e160a07dc04906d603f407d8d6d008130a66148cd89a7b038c6b14d0f97d2336c2fc4ca98a46131a45dc3651175323e0c98126990f391472c4c2b8b2226825bdc5431ec5124e1ce8397031a124a381c4010e0525a666e9099066d236651e8a450d4a2902454c94d145903e607c8a1e90c328b442bca0f0f0316544d0452f81220bda261c2f9098514967258e810731130e1d18d57157d11a61fd89fc8873435403742e9843a028204fc3b5013d092e23a85708487064c2f1420f893211b4261403f80920dc417482f51f1a38643c081ad007e0aac14e82a91b2e090a01fc04901720bd41b88f8d1c32089c12581ad00de083c21c803f093211b42618469198211140c88169023d11a6387852488730dc406888d8849701ac036853b041e11dc58a824b098510be17a8d7a84af0dc40248d0f04b102e605c8371009204945bd846916a2038406981ad10ae10bc430843904ae14bc12b842f01722d440d6804906e2049407086671a7a0ba400a8e2e8a5f321c5f484c509fa2a840374257817201241b8812501a6215c5a881ad085e218421c80e116f6321c05c8b5100920dc409280d308d2215c21781ad10c210e4020849917d2095c100853b00dd10e62c184971e5d10be42b80b91ea610bc23480490cce1274263852f00de08041778e18885f024405c8b51035a0dc402488a90cf6320c21784391fc232a2454c0b900920dc409280e116f6299a42bc04910ae19e466d485781722d440d6804906e204940698b7b0bc621847b6804906e202e45a881ad10c22dec2f184691152215a430c1f710c2004a42bc04906e202e409280d301c21cd44b4867b000a215a4b4cc2b1c5d22a62f1801b0e6a1ccc2f0800504ae3e0c454446986e20374120c1b3191d00a6014806e817319e405c40f98a8628b205cc0f906e2012405c808f01fa06b461589690482006c718424186e202e40d68c8f01f201240c88257063e1ed205cc24101f20dc402480e101a603740898d6d017211a42628497020935b600d81f700c62dcc0098105093638ba234c0b908d23d1403782ef1bd903e61b880490cce0ba407c8c61093a35bc0698735020903e6333837100923b8407c8191035a021c647849901ba131c26284fd1e8a35b403742e984520ba412c4ae395c629126f6cca91baf024404682e904b2243c21d4d6f86e2012464784c7098a06cc27e86539e8a3dec037424186e20124191824104b210c4647424186e2323c1b88325048207dc1918d6f035a10d40248dd70452194c3c0852f098d375e11982d509fd320600c810491b303e40d68c8090572c7c4158afb0c0e305c5cd8ddf11b1149632d862e8a33146429286009b33038c1b78f1d0251344e17b82c505920e5a60ac00d13d12e4e1da83fb17160a4c5c988c886a70d4c1fd8f7d1a2505ce4f98c1513b905c60b98171066535de133868e9ad32d6c49c4d3d8cba24d24a4c3491b7d118e2318a28868f0d1c4d5416f8d7a252438f414d82de05346bb4d2d932e301c4e448a7802a004400988a6933326cc1b18998998306b4660433984260ce268dc6cb0e4125564aa8a4883b7076c1164d0f9c3232ee0eb823285030a741404ca58b1224da231ca1908c62952650cf1313f10b1e02482c6993f2df427d4c97952a080c0374c7f87463502554c54b0e5a0d245548f0a8c9f199c3274c7d8e220b1434c4c7b901e0282636c22918cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f400882ed0e3d3cbe4be872084c309842764ebf9d7e291a793cf2714a61ac45494f278d5a1a947c44f1d8b263b8a75fc6a51495286e50d8ebf0f3a0d3472b4f158d4a1ac44c38dfb14b13b8e51a86a514613afe78a8ee31d7e303c39881851dad3c5650d8e57067e3b2a785ca270d4a288a784ca170d4a284a50dc9c714360cfc4ef4a1b938e3b8c75f834d0f3a303c0c28a1b14561ccc84e4f07800a2362771cee3138e0d145044ee39cae3b8c1a28a009dff2ee45184ee39cae1a941a28a049daf003446c4ecb9d96275a75fcebf138e0d2c4d64ebf9cae0d2c74ec9a90d4a269274bc7771e8a10fc21e81b71d0f0bcc0374e839d06062c00b4e83817a062c0a44b3b936227b44fa89e117ca2d6c4e4474f96761b8c3a74e818cce001273fc3431ce70be44734e678dc62ba2644c2f906860ef46448bdc9ccb0fec0204c1583721ddc44f46198c3239fa5edc63113cf081c0ff8e0c85bb1cc416e49e397b621d216ecc151cce272416e8e650e6634044f389e3030a400a733c3d113ea0b7433489ef1cca26c410e8e670e66279c5db89970b2a39a668089e29ccf23944b1892713c21c0c5544e6585ba1ccc4f38d0113c63994801473d8c66303c39e42dd8e66279c1e889f511ca258c4938e6713d61dc416e86770c6600743a089e1132e0db400989c885bb26c416e8c1513d215ac8c4856685bb399c4f587710e6627b44f782dd1c0e32e216ec7710cea1d0419d853f043a279c4728963181e0b740a39099090e27247698f790141399e39989e70b8e399c4f18591132e303c65c4e678e6642c2732c9e9001a2e4c31983d1139227d44f088e512c6249c726cd3515652ed60f28bb51c6d0e9e39d88ad163e0e9a719c511056e1eaa703c5c51a9537163728dc49bf707548cf4c3f87fe30fa6e2c3fd0eb9366617f80c7062d2ed6394872d00cd11765da861f0c3a079422e4d7982f6060483b4d6b97e231f66fd8aa6973315ac6cd80d495530cf45cc4565981e1592471c549155114b617c852c802b007400a44c38616238a0a2c33d0985036e1658c7c810f036c04341398272021a09fc13f010d0346068808681ab035404340d381a6021a074c145010d02ee05d8086814f029c0434019803203a20a4c0190291005e00b8148820b005c08242d984f60b62696c1ff03b9337e1fd89fa99631cc44f98cb30e6a3f22647c5c5151504ee09d80869847018c06b832297c7157c5ee467188da19c22abc7290e8e155c30e43758e660dd40dc8fa1191e381a0c2c0e106de013c6cc8a730e66061423d8e671e8e0c925ebc2f90c0a0cfc5eb4bbd843a1fa440788790472239c469831d1d612e667be8cb096730d1417c8b3897272d6c006407d80f601f43734b3983d6220a55ec2f903d62ef2476cb390625220e14983b5110520f62b3856b1f1611d4686480b9af229221bbc6770ee21d041bb83728a3723f44bd8a2f203a2754415887886ef0ddc1b68be28a2736245be85130092146a3b3c3411345197e4be865487c70fec4e5431f82d20aa418f83e285a70b4c11845a185f20d445c944af957a3ddc4e54485801a287a1e8c4af090a0f446888a1e894f129c4e8448587a2121433a854f0b42197c25784850cea19dc39ec04f0e660dd47d08ee30326393232fc4850a9e1cf2257c3d1090a19d450783d1095e1ccc7818a2d0b1a28ea257c3d1090a197c33b88ed147a26ec51f89fd13a60be410e8345095e3a0a0f1c1e314651d963968729141e26ec4d084a7147d12be4098aab160a203c58f8605043a2e7c0f58f91095e2b9a1e8c4850cbe1d941e8800c8c831d4441e856a8b4f023c04686f68977270c4da8ff31371121625d8b9915761d943a8816718460f7479e8d6b0d721a8c476856b1da61cc47e887030e66002c32080f90e5e20bc3eb881510f221cc66f8e531c66121430f85870c9912ee5cc8abb0eca1d440b38c2307ba35ac35c87310e661c0c2b5800b0976394c66f44bb97321ae43b28d6b0ea2308c2b587310e66002c55d83dd0e0612ec3b38cde89772e6435c87651ad63cf476988ed0ea2308c2b587311fa21ccc00580f90e5e20544058abb07ba1c0c1d08d2d1b8a337c25d89d10b4e27ea05fc0bf010d34b669689e48c83274450e89b9146228cc3208a349b0b36144eb45a1943e16844d04cdf8e66337c398876314821b6451f4e5d88023f72423c2670ff2211c2744e5983721ddc2224c4b8cd6312a72bc9c30d4a26fa726c1b919de3d52721c76f0ead31a62e389d08ecf1d9c6344e3d88e201ba71dc1950bc538c63b58f730eae14f41ef40d781ae021a5c2cb851ee512ce2598fa89a0f1adc6834e2b8c5e18c423d8473040607e40378e5d010d388e37586ed0021387e783878e8a67023c299445d8efe11745484e1d832a0042207c39d072e06342074e0d9eba15ac6cd80d981b2021a6f6c5670ad611d46828dbb9e6a0e625e4c2f91791365e13e839c88071b94201875c99871ddc6614d8f893211ac25f4d6f91fe420a6b6cd6d1356319c6808a190e6a387a6b6cc671a021cd447f4d638c6218bc103847b00dd2f4e5e990ee9aaf38744d58e23145133a666b8900997710341cb46f58de61bd40084c83881a0042633c73518b9318633182f504a530b6691843986ca33547a2843889ef1ba435d872109ee1a5a5e3c1370b692ea635d853d0e39) (ReplayFast.packedGroup 6 0x47634c869f0a3e138a08dc6750ee214fc153811b00da14047b9411b854e046c4fb86750ee21d0429f8e530bf204740d781b519b62304008845116ee2c5424142a78ee214fc33a874113ee398c08e8602823727dc33a87710e8214fc153856d0236398a153c7710cea1ccc39889f70e8214fc15388c1023615aa153ce550122148c15349f78a7e1dc433a804b0e621ccc68749cd81a602fa46cc3ab180d229e374869890c7218c2e885b10b6a1474008486382862a8a429c59313ed1b4606780031bc90c7659f8d3d0da103be4e980ef13be23644ec88a713ba26bc36e8efb0dba1b5c4e583e30ed23b4c5ae85c510c63d0a077c9af114e277446c89d9043a26544e58d4912be2384491901b115a22cc45588b715562a143ca8c371392274c1f186dd18260c746e28efb11b63ad419b86d716ba03bc2e288531aa2275a46cc8a713ba26542cb8da8914f1cc4453800d13a5229e4d789d9043a012c4ca89cb1a9223644eb88a70e660f8c4e880f10b220cdc4ea881315562cb424388c0914f229c4ca48d9932a3404453c9cd0b2a360236ec3e30eb913f603785f909fa159a253c9cd132a129c4d744bd83620042223c33f069626521cac59f13990b0663e8bee8337230c64987a0830b3ef477f8a4680f31dc43a040158e8604943ce807903363a747af86a5130e252c1ca8f09030a3ff45b483fb05823b2c59c8e570e660052160c07903363de203cc74300f2049476b879c83371d0c092879d03361dc475f85911de1066e3a181250f3a0e54784810700f21a8c399819b1eea3b8a0cdc6750a7e1c9c3a08eef1a1d055e21082db0e45049639c80790e863c1c1ca8f0916e63afc29f8125116e1e544598aab115a06147fe88a700f23f4435187430582395c50d81570e9e1b741ff802f0eba107c36b819a82af01e4160874314360e547848b731d7e14fc09288b70f2a22cc55588ad15f606147fe88a71fa21a8c1dc874b02ae236421082db0e421b5c3ad863f0b8a121c2d784bd097d0b0622382c096e7229c0c28ffd024a37144568afb1ef630143fe8f811e4d1ff61ff8c90858308d4453812511662aac03c8fd10e9e2dcc45381851ffa04946e288b70f2a2da47bd82e311b63a9c5488f270ffa00bc1604b73830a34aa1d9c3b90b7a2f72092c4470e7503ee24b849b009203ec092812701a606bc0fb8b730765111e0c283491ff90e560c28ffd0e860e543ce8f130e860e543ce859f1e1616ac74e81851ffa2da458b844700e201dc1ff80411ef9111e45381851ffa371403c8fd111662aac733888b115a2bec22385731ef63c9c02883b90e9616f43c388b0973f0ffc7ce44478e860e5478e879c872b12b40c2874311b234ac03c800d0ebe17141ca41858e86111c3ce8ef10e86111c3ce8f470c66395c7b08f09030a3b2c45380791fa212342ca8b9f1d3a21e45eb8f5e9ec306147658743088e1e747a38f37114e01e460787331d3a18cc7718e57143603c410e80a1101e2f5c8d241858e86111c3ce8369030a04bc78441858e86111c3ce8f470e663b8c25681850b2a3a720c2cbb70cee06127a3c743088e1e7403c8ed69e6f1d0c223879d00f23b5c3a184470f3a104c4538f471d7e3d8435286b10e7a18cc4a58e9d1cae286c79b82f903d62f5c5de4f478e86111c3ce85c71de31ccc77144479de2111c7c88ebe9e2b125c2358e289de3111c75f8ef10e76166c2d48f0b1d3a2d6c7b14ef1895a111c75f88a700f23f4445688b31556222c6028ef114a625fc6388bb31be62eec2e582bf0f1a20ec419832d865a20ba778c4471d7e229c6028afb00f22da42d4859b1d3a3c2c5ad8ecb1932324c78a44478d4601e43bb8f470a7e1d0c22385c50e723e1c3ad477d8eee0bd477844478efa111c7844f8791b21b5c002871c9ed71ab46388df31c6a2eea36ec0791fa2229c4458b691ef63c9c78a86dd14a53d1e3be8f089de314fc778477d8efa3d1a453c0791ed51df63bb8df70d4601e43bb81b90b8a1df478587391f0e1d6c36b86030eee14f429f85370cfa013c38f82f305da01bc0088193114d3e1e3bb81b90b8a3f0c44f4f6386863b2a3bec77d0e8623642e985891dc51df63bb877d0b3e3c2279bcf631d952c0e17c8b03180d01e63a180790e621e7203ccf371ffa0d24695807911b63c4a7becb5b1d950b06170841e80f33cdc6958f7b161e01e403880731e4d01e679b8d2b1ffa2c3c7bd80791e4e30fc7c340799e6e34ac3ae8ffd16d201e41608aa91d961cd477185890b2e3c2c7bccb5b1d393cde7bc8f8d1e6e06c43bb86d715021d6c7be85c51f2b17fc7a9c1b10eee1c1c29e8b0a9e6f3cdc3518f951d7e1ddc7a9871c9f2b163c7c34f918b4a3c227c6c6a31e6e02747bccf791f0d3cde79b8f878e6a3b8a7bec9f10d4a27b279bc6611e6d3dee35786ab14a5176e2ec85db00213de62c78ebe9eef25f448786549eeb164475f4f6f8a6a131a7b6c5df0bba004237bc71f19561bda7b5ca510d4a29627b0c7311ec13d8e39983691dc604bc2ca8f089ec33d7c319804b1d3a1dcc35187331dc6165478486750a7e230408185230e393d7e3988f5f0e7a3f2a7afc7331dc61cc47de8bb91d7d3d566c182dc9ea71cd477187430e621e7429f8f378b263c2273dc3671e8a037473d843e813b1ddc4be809d1e6d3d1e2d58e9c9e7b1ddc2ec85db1e6f)) (q (ReplayFast.packedGroup 6 0x29341c4833b0eee06e41f783ea80ef2c8457d83ab0e9601dc1a18d3080ef2bec5f883ab0e9613d40638297004a051440c82fb0f161f3c03b8001046a072c0bcc82f00f6000c0e381d3070d01ee0638afb17e20a5c1d5874b09ea051401287a70ff21e8c3ee878b0f9e206417d81f1173644c405a813100f605e43ef4077818e009457d8bf107561d2c27a8297028a1e2c3e7879f0ab2206417d830b0bce1ddc0dc828d03960e344178ce1113e0fbc5538b47038e02d46db813100ee25e22acc5590ece1b444d085a914751b462ac837300022bec5f886a3018e077c63e86310ece2bec1d585590e961b443fb85b90b46268a3fbc7f713391b4657d8bf1002a19fc3b383ab0e9613d40638297004a051440c8b2105f6153c1a183151a621e2c3d387c10ff21b443fbcafb17e20eac3a584f5018e0a5c012814516420bec1ad8c8d0b5236da3b3cafb06e615645f883ab0e9613d40638025028a0bec5268c990ece072c41780c7004a2bec5f883ab0e9613d414b81450f161f3c1b9881906160e0c62380b5026235e46594767861608d46c1455986e615644d5834107560bec1b98559164226ac18a80cb1c0115662f38b2115f60eac3a5828d06861216698838d85f60514063802515f60eac3a58bf109ea072c41782970bce2c843b38314851b031c57d8bf1052e0eac3a584f5004a051459082fb19c60d6418a8d3119961d9c2ac426b837214dc6558725195a09aa063cb2105f60eac18c8023028a206457d8bf10e9613d40ad80c70c2a0a341c6878b19961f3c41786850909156657d8bf110320bec41784010d0a2a9a1c6c2fb10322bec42e428d96420bec1d5831915f61d2c0ad8bf1018230741b98145103215640578851051a37241c6817902621f343df87f690a302bc2ac815b09ea0304011878b0f821fde067835b1b3d031e59082fb07560c6457d874b02b6008c60e80c70ab202bc3fb8341019d1fde57d83ab0e962fc427a814510320bec3dd87c10f921e2c1468dc903a70e342028130818f2c8417d83ab06322bec3a5815b17e213d40118c1d06e6051441780c706b6030c4a78a551cea2142063c2fb15f62fc400a867f16420eac18c8c1d06e60c2c06390bf14a9031e57d83ab0e96056c5f884f50046051440c82fb1c7238dc3c587a70f9e1f043fc86d122622bec35383ab0e962fc440c82fb0ab2031c417813102f22a9c5a387f703a51f7e7058aa68ecf15646db4741929e243453e46398cda39f22adc5931459072e14b8f67039512be23d8c42890b0e1c1c681791a890dce1b9855b090a2c841d582fb0ee218e42578a010cd21d0419d8d36895f156c1b984850c722c841d582fb095e26cc19f8928895f0c2c00e84af1a6d18e62ad837316420eac17d86330e7a34dc223c30b088e36d22adc48516420eac2ad89ff0c72291c3ef8c1d067e26f433b8bb70ecd1f7e0f58633137918e6242855b13fe0dcc3348d01176e1ccc8b8455b890a051440c8afb07560bec64c8bf10e961a8c27a855b0c2a23640ef8025052e18e468387a70fbe000411a863303e227f40e38aa51f1523661d5837316420bec6d1455b95f60eac3a58bf109ea32640a2881905f6005433f855b1202332c42ec4011b91156e57d8bf1002a19fc1d5874b09ea32641b98485028a38e42ad88f913fa1e9c3c587f90f8221740f5882290bb153c40c8b2107560bec60e831906821b422adcafb17e200541d5837316420bec6d18afb17e20eac3a58e390cfe13d464c814510320bec01281e50f4e1fe4898812b223616c21b9c3730e6212145908afb0ab6287c51e89fd10ba299446c89a094cb19a45d5485d8e862b8c5f7455b947e12141d582fb0c0a20bc4fe8a1f0ab6208e31989ba8ab72c8458f81eb0ab60c62242c81915f629fc1fa86a3154e097442e8615002a208c453848516420eac17d856b01820cf418a482388262c8457d83ab05f6153c5328b891046229c00648239642208c51d801d1341217657d8b8b10320fd45a3815314fe13d435182fb1b920514590833d15be2b543d381df111e1acc33f80151a7221742a7800d1be628fa42ecafb14fe0bec40c83f51b922e2c27a8145168e054c590833d15be1e9c56a8aa70fbe071c0f8823500ba21742e1cafb171620641fa8b4702a629fc27a80010bce170a3fbc07b026105166a889670fee25bc04c856b018205126d4c9730b2a255a6a8cda9018235426d4cda913162c841d582fb062a379431980009bcb1cf41a089569b532c841d582fb1aa203048894d818cc639f26a8c7f70ad625ba3fbcafb17de153c4bb87f706e6262a3fbcb2107560bec3fb855922251fde3fb82fb07562c846a880c72225354617d882f15f62fc4039807100a220646a887cd0fea04c40e98cce9aa30bec417805316420eac3ee81cb068630720e5c61703951fde57d8bf100e601c4028881916420eac17d835908020c545538b47018e1564098882f0f9e1fdc0e94d49874a2f7269ec101002134ae074839c9a1f424467885b49923050c54f4c7d8cc60012260c4c10992127c0024bc79eae00f2551caa301c9178e3c785e30b5d2e1e3058307860e20b25bbc169178e138405f4b738d563daa5b4c2a902d201ba551c1f9040601bc09d85b088cb1abc5c384648a7314e423b84c8943707f403744e38c6e11cc04342a781aa15aa0dac1b11615) (q (ReplayFast.packedGroup 6 0x110439281b10789026e03d821307b2026a016c3d90e7622ac542807b042600b404dcbeb12c500b61f5896700a60154038807300ea01440168f8907b201ec109809b18063e3c36b8b9d0e7622ac542809712b614241f788a10662308417c83c712be0e740b08d728a13014c02a807100e601d4028802d1f120f6403d82130136300c7c786d7167a2b2411943eb87b201ec109809b173a1cec45b879511562a1461a8e890fba21dc4b1409b87b21cec45b87950dd2025c4ad873512e60b8c2c7896712f600c43b3402d87b2025c4ad809b0a1225bc1f589670a5a1a8c36386c9162a263c0168c29076a258c4af820501c6425a296c3eb12ce025c4ad866d0a5a391c4af43eb87d6025c4ad866d0ada2c540db8cef0ab225aa3efc8ad15f61d245c6875c8adb1ddc04b895b05ea01ec73e8cab0e4e1b5c6a38f531502258a284c3eb012e256c336807b0b1225cc2cf85a312d6255c651849f0a12259c45c895f0a5b01ec10982e307f64544414450985ea00c416a825687d725ec2cd8d9d12dd0f1629b801085c70f6428441458ade11ec1ef8326813303ac66c407b8132258c20087df0132258c038807300a601d4028805505c6300c0a2896b00f625bc04b895b05ea168c296407b812e256c200867906020f6403a807300e2015402880531a023e2430287dd0e76259c45682f51a2220bc4c7807b150237cc4af86d7130e10e435d8c50828b01c4039805300ea014402a8c0308020f143ef814512be100404b895b06ca10e466a8a811be61b5c4c38b1d09f20fac2b6414588020f643ee873b12ce22b40a2898f1a220f12171c73512e60b8c3b3c59312d50b8e04c896308021cd44b983d90ece259c1718829102233ec2bb8ce68ecf025c4ad86670e6a25cc2cb89571e4200fa04cc09907de025c4ad87670e6a25cc2c9859712d6255c3338f21007e1f7a3b3c09907de1d9c3efc9670fbb0f643ee476781321ce4205840d00221cdc3b3897b0eee1fb23b3c09712b60bd42d285a912d614b64ab83711af5026603a807300e2015402880530ece02646018df3130e1d743af86d70b8a2bdc4bb40998e6a25cc3b383d9012e256c04c858f0b2e16244bd895712de3cb460a8b5b131e259c4af8b5f0a591f767898b1305c51d9e04b895b07f6259c3ee876712d616942d587928fbb0fec4b3809712b625bc2cd85a30f2725ec60a89568ecf025c4ad83fb12ce1d9c4bd85a912ae10be1b8842e8ecf025c4ad83fb12ce2c6c21c8c151bd91a1609c806e8c2f15ac06f8f5c8b171ddc17a88ad15f61d743ad83ef169a3a5c21e81b10742388c3a48f37090b19b459943d987b20d244b343d987b225ac2d5859f12ae25bc1a18b5b12bd0f6604b895b06860d3c4af80b912ad0cfe58d8438812f025c4c5834d012e262c3c983d8812f12144b3861712be01c4039805300ea014402a809718060cfc10e8685181e1ccc4ab89730b1603c44b780a11a02203c5eb8f888d0b25ac6d885950b1a255c39e897a8c2f12144b38235025e25ac02786170e660dd46d4412f86d204ba242c3450909170e0068976890b1214284c3fb05c5121641487eb07b301c4039805300ea014402a80971e92300a04bc6b3012e077c1a687dc812f014c03a805500e60144038850915260f644af8731131612144c785c3012e25fa2e1c35903d646b45948d74812f195c54a8d390c6a1cc44c583d912be0d645bc86a30a121cc44c583d912be0d64242898f0136025c582823d042615644b58f210e7622b40a2896315f629fc3a48967074225dc648813d2042343a2acc5ab12ae167c03b896e890b1cc44c583d912be0d64029807500aa01cc028807117623e240f587dc805b00b474443d98d660d341ec84850ecd0fae2cf85ab07d50f662848559131e0c9c1d083d90b86259a2acc05300ea0154039805100e22a4c39d88ad15f60c9c1d08b9b0e9225fc3518d388a1314242ac873113161cd44b9834d0fba077c2c48593090a25bc4b58b1b20f1092e1258f448ab3259c3988685131514264af805300aa01c4039807500a214247c481eb0fbd14263fb85590a11214635b88a68fef257c0ef87df8d660d643eec73b15ca35d23b3c73512e51b4672f86bf0c5e06ec27c81108d671cc44c5468586be026c04c873b116e1e541fd841e8c2f25ec2c68db08b871cec5898e888ab31cc439a898b12e6164c330896a890b16242cb83eb92de03844ab438da0b22f2a0f9d0ff03e50e260008dd8851b021c2b541d386ce39620e5c365169105e658d806e818f07e41018e0c80ef078458a4001818e074c57d83ab00ee1d2c590830b1e2e3394000828d0909031e57d83ab06e601dc3a58b21046a031c7548d30818f2bec5f883ab0e9613d40638297004a051440c82fb0f16072c3e7817880f7031c40c8aa7038e01ea0e9cafb06e601dc5f883ab0e9613d40638297004a051440c82fb129e281c1fa8aa7168e071c0a987a70f161e7c447885b03a620bc4bc807b046a170a0e9c2970c2e1a14359407786e601dc4a78559018e00940a2881915f60eac5f8874b052e13d40e98401154e071c1c4823503d6332c34280c7004a2bec5f883ab0e9613d414b81450f3e0bec185882f1b0625e4702438995f62fc41d5874b09ea031c012814505f6072c03d882e83a70dcc40c8b2107561d0c17d830b0706052c2de81531a62) (ReplayFast.packedGroup 6 0x140d680b906ce041c384842d0dfe091c13b85c50bc21474190829d0d3a32cc1cb8e78848f1bfc33586610ae6121c24d824b00221e241368ad2848b040c1b38245092e126c25c83eb024e04a407e80dd002201bc17281fb0876111438490c4848b0014081803301720d9c39d88b311562aac54282450e6a160c075832306423d2c06e829d05560a8c741843b088a0e741f786ff06661a641808e78848b0d9c2e281179f86067a002c1030e72045c39a8004822f0d9c08b82e31e8a040c12384c1086a0fac1228011006e12c42e282ed1f8610ea258c4c11e8a0d9c191900f0b6109162ee8244886b040c08b82e31e8a091c2608b5b0ae600cc05c8367020e006c0e180630e6a120c25f843508a614d425844c181fa177c2c144b18022057c176870f0889114e39d88ab150a22cc55588ad016239e221acc91006e14d40084247820615cc01980b906ce041c39c8487093e125c00283eb00c6092c648824685c7045c17143eb81a600f409142e380da040c1b3873918c614ec17183c3192200dc1238f6d21ea12fa171c1030e6a14ec39c8c63020615cc01980b906ce041c171812307d612fc2438497178e092a1f5c06b1d9233f2171c53b0e72318c2b981071896092c2439135097d092e016800d0e7622b44558a8504960c045408cb3080202c44738511000633b2125c9ef13da25b44d840b1805a003440c8301150232cc2008cfb1d22239c2888ced00fe02cc05887f9105e311c1c7828b1b19045e39c8103006602e41b381b3035a318c1258117093e125c24d801105da0b8c08c80d30e7622cc55583eb0a761304280815f0e42416c73c43eb9e8a0d3603781fb06410b8e1b38e25035a040c39c8c63049606cc05c83670afe312c49088fb0b61045e631824b035a0d9c08b82ed05c614ec26384bf02321404393843506450b8e0d98b5b06ce3d1403783230232131467a83e721ed09de2c181130645092e0d682470496045e7b680110a6a045a125c3c306ce102c2e8839704da09ec13b8c8b064603a408c8f82848f0f0c24b849b0022102c2e8839704ee03a208bc7350b06001408b84c68207464453580e104963fb204bc387071e05443db403788160e5c162843a806b07ec0694033869a02e45ad89b70b3646444de400d801a00cc4a780970686248a006c035006e340412388b3160a003448f8aff1246025e01b82e30a59003601a8103125600cc4a78097124602e4006891a87b300c4886897c848f00cc12340978066253c1ec873a806b24bc019894f006a025a081c10312360b8e019894f001b00344a385970e6a24da081c03702062d6c49141038066040c4a740978b2624da01ccc4b19ea3d2a01bc9330066253c6528035801a1cd44a34033801a1cc44a3400d801a24dc399894f0066246c1a78452806700cc49f803506860d241a689231256247c05c82e2806b00dc01c8c391286166c2d289331a0224ba019c3eb012e00dc01a8033102622cc77589270e760cec1a18349069a248c495891f07862bca019c097006e00cc01c8b051556191c59686451296250c36b86b70e461c7416d866d123e0d3411e43eb812e14a429e853f125e0fac01b8035102622cc77589271e261cec4958343069a06e479a89231696247a1f5c033007220fc258859f08b2159c49942e38b4a24ba04bc2e307d6248c04b894f0eee24fc2cd85a9126614b65ad891a8a130d9457a866d040a0f5c54a4453806e00d439d88b311562aac5428f1111150b8e04b8037006a00e422982e3116622ac5558a85168a0cd2229c92b0692253a1f5c097129e0d0c17183d991562a1445242e3812e091e39d894e82070d544528815116e3c4a04bc00d0e6624da006c00d127501ee3b886b71ae21c7429b84530d2d0036006894f00f6163c49f407b801a253c2c9892f1bfa025c36c894b226600344a7807b0ae618ec01b80391a0214fc4a18be9165a2aac459859712362d6c024892319e6247a04bc00d129e00dc01c8593125e340429f894318721d6c2cb85c512363bcc5ad892b06aa248a006c07b0c76025c006856b01820f4403c89530676040c5ad8bab124624ac4528af91d85040e2b9891b01361654497409b8ee200342b5853f1ca6091c0b281031c7d025e49f85c70b1a1644497891b181e2d74495407b806e00e403d894f012e250c3028b2d10f22c7c33a892f0b0e24cc8d8893a812f01ec4a7866f125e161c4998627127501ee31d8739000a24ea03ac3030da501ce09d80be80e331a44ea405584fa09d409f813509ae01ba029c08d081d01461e88a42805b025c4ad802d131601444bb800d00aa014c4b5867b00e1014e03980530b2a25ca02ac07300a601544b94071805a262c04b895b0c6601e44b3836d00e101ce028802d1316255c03985c280e301c44af4073805a262c04b895b0c660144016898b12ee2e4c4af896700e334d4038898f076a0cf47448b251d8501c601683d1131501562c8897a80a700b4399898a80a31acc016c07b012e256c10983d900a60154038807300ea014439d88b3155600b45498bb3130622dc3ca82e312ce0bd44558a8501360fac1f78331066e0be44af83c30e6a25cc2c780f112f6074c4ab43eb80f6084c1ec805300aa01c4039807500a21cec4598aab005a2a4c5d98983116e1e541718967012e256c39a89730b2e163c3c943c58eee)))) (q (q (ReplayFast.packedGroup 6 0x91e016800d20c10916016800d1131090e016800d052508460068e74841300340168310840700b40068f1a83fb00b479241f3801a342a0f1c02d091d070e0168e34837b00346be419f801a25e20c7c00d005a370a0c2c02d1b6d05ae006802d19d90026006800882c300343c24149801a1dfa097c00d0f05049e006877a823b00340168a7a8233003401687ae822f00b400687aa81cb0034016878c817b003401687a480ff0034016807e814b00b43c5409b805a1e9a02ec02d00b901ce01687a2806f00b4548401d805a1e7a00dc02d001a1e82005c7330e62002c00d856b0ace00747c5917d006e022c15682ab05420e5c2b3837705a6433c074909115e2171420588b0806f1ccc398800b0036159c00e8f8b0ad6429c3ba803706ee046c6c48edb0b5d00de0b08d9b1eba2a7405d401d80361ccc398800b0ace007435b86271b3611ec6838e2b17b6242c08b401d8e661cc40058037003a19dc03c809b06da247201bc7330e62002c2b3807303c2029401b8d5a80e71ccc398800b0ace44cc72a804b118224746c491370f1e388c58e401b8e661cc4005801b017a01cc58d85670ad611ac071808700de10dc3cb8d5320b60b7205ec3d10e621ccc005801b017a039408c867b0aca45dc2b1800d005a1ccc08e88fd145e004c4d1411d805a00343998b6111ea393208cc67b13a227542b28cfe81cb1ccc398800b0ad602f403983d11b060b740a48e2302863c0429240bd8e661cc4005801b163602f43198d8305ba3cd42b58863181e341205ec12f003501ce00d8073025e006c03987330e62002c41e806d0ace15ac7c5846b22fa02ec735827103f602f2039c7330e62002c00d8d0100e6005433a883d07a203942b28c0f1b062cec08e81190acd047633a87330e62002c04885350a6608c456b8e4b023a12fc23580e904e23b74867411d8a6a125429180e90e420aac86740e5803619d43998731001620f4034806d01ca0bcc3b986330096360c16e8f35192206f47d380110a6a32a439240e58e661cc4005801b1a0201cc00a8fd101ca230c43888b10b8a3efc5fc8d050b6103963a483a1225e04742b5407387a21ccc3988fdb1ffd006e00d81270d96049c00d80e503fa01cc39987310016159c7c58473017615aa093c07300361ccc398800b0ace3e2c23d8cf682332df42f1407380361ccc398800b0d6e039409382111532178c26c806f0232038c0ff80730276090c2d841198e661cc4005801b0d6e049c54c85e309b20844072811900de08247aa8f43027a38ec62d412780361adc0728203040e0a740fe82a9151e34ac7aa401b8e66049c00d86eb02d6178a00dc1270e661cc4005814902d6178c2d78697184a006c489416b8e661cc46c5800a82931ccc398800b049a3e7c09e8c1f10c5049e1e887330e62002c2a78fd10292049c5278a491422291c4058a4b17f637cc28d887907f617ac1b489fe82930f443998731146628d45188a391d6e05242e28fb910f241343ae863319bd0526398873303c5049e1e88d590b8e1cc409386331161049e3998731030a2dac16e85c70e6222c4016800d002a171c3988fd10e661d7c3ad83ef024e230c3a483a1072e2b446328efb029221b45678a0b119e24140cd4149805a003400a861f19d207ac0cd89c2824f21c443d861f1416077c4678c65138207ac77d411d9a0a218a00dc01b1205040e89b810282332a8c10181f9048616b403780d9017d018e317847b08e6045c31887710e661cc42d381191eba15ac7d2816500c5046639882a90546124c1cb840b0ded045e08e86991c4607cc54e8e1e806f1cc401b8e22822b356c2b341038cd22c546b140bd881e408c1cb40a5803a303c08d40638a3217942fe4037809e1dc439983d10dae06bc01b85fd0e6e013c1ba81af0b8a06540c9818f024214943818762806f06bc3b8836f1e1a049c38081930c0100d618089f2806719e425f40179b9e27ca002d19116b600cc3678005002e0e845718bdd1489005e1b38321006a01b405c80171896082a00bc1df006a040c019836703fe076400b8b230e6a15fc2e2803700c6045c29d8b5880c714ec25f40378e7622b458f84590a0213e434f8fd10c42469200bc367064607640ff81c3003600d4035800502062d6c2b9803301720d9c08380370e6a005c1ce80630496121c13b40638ae6041c229824b090e160c08a8e2f033e1aec84940378ae6041c07e8cbb0b06121c24f824a806b00141b38245006e00d40d685e119b604641914035806e040c0028367006a048c06e832100de0a8c14e81fb08760fac0ca8149048e178201ac037006a040c002824516b602e41b380fd0bc2336c28b8115097e0ca4171806f014a05ac031846d01790b8e1b38329000a01a4151829d1d0610ec123c39d1ff500de01a8103000a09145ad803306ce09dc39a858301fa0c8c1908f4b01ba04540ef829d0556081c1518e83098a10ec1ce845907ce1cec2088b81115a3f4458f86211da900d60818245006602e41b38487093e125c24d8037036601bc1918035064100de2b98367020e0fac031824b048e03f401b8010848f048c06e834c814b02941054245848a06cc03781ad000a040c2b9803301720d9c08386610cd60bcc123843d05c6178400882770816121c12542e3893609dc19082ab1991091e17986610066040c39d88b31556) (q (ReplayFast.packedGroup 6 0x191459088ad0e92369c1e8464583d60d447208bbf17ca0f4652d83d114b9025652883a1076a29741e88a5b177e02547e846378016296a319c2f91c59189e1b88cae8bcb06e470a405f8b3e017a2f1c2f50a55178621d8711087d05d63bb866d05ea05d473e42998b760a622ecc3fb091d171e05483328b8709ec23342d38d323b943914231802214dc2ec8ef28033006401e422f845e08c416982d5167916b6485839a826304c43e5811c8b4f04bc3fa413f827e0e62166c2cd034d16861088620859b02f43ea41db859a076a2cac7f30239163e1b38a968acb3d6c1ed44a18942315a120c0df0481156639c8a6714e215642c785651a02291a2b2c7390aca24e407f859514ce34d42b1459581fe159439c8a6712720d644c281eb0e56386c3104591813600dc400879b1bb9158e1ac85628b1b19e429d84c884830dc412040ff8e72299c07f85668a271b5c59740ff8e7224f453380ff14e20f9623a913c82bf08cc5ce86ed0d3103fe2ac858f137a28ec0368739127a29c40248a671d02144c07f8cdb196903fe538873914ce24f40368e810a2616342b285e309c20bc435e856b01aa07d442c815f1c3203fc1f245139a02144c2f184e516fa115471445138092260466d85130b5d1636538873914ce340449e80490b1a3a042b3856b08d603542c885130bc6336c2d7459180d21b0c1398d530e9a3484453870517d1163667c85588acb1ce48758a668ab31ce449e8a6714e235a417c83431a0215645188d350ac915fe04d88008ab3159c2b580c10ab115b624e8f6e8ab3156423a856d2279156639c85588adb0bc4024834305f21cec45688ab16422a1418b81df1c3209544fd821317c115964dc856383d62bba2acce81145915061da852f863639040608ba10c4114b62cd8a3a836b404c29b853d036a0042258c7351459019e03384b0824306bc77481208a430d2c54d451d8972007228dc3db1c85145e0ca8520894f210400e44479dd202fa20ac5c50b5e290a1bcc0e106d6081419243759ee6310c297854086e701a468d82a315290db60a6841a86d30c7c31b433d83ce0eec47541cb83ee072a174c9a50b2e28c2167ce6b0ba10a46278814683270a540a3c15d0309046e52f834313b5045600a874681ff050c2d88115032a064c07f878e822b050c328410394c62e6c52a40ff82860e6472584d918b62ddc03740f9806a20b2044c0ff017d01ee35686ab003901e66708df513890146008890f059e34b2005c00b07a22914028800b147601e400589fd011201ec00588f913a6031e69a842c80f72d6c028807b0016031c00589a0818f164451d407980161ccc516800b00a228ec3998d2f0016014451d8c0f1855018e6358a2480a31ccc005807900a208d4027806310c101460288c0f00f208d44fb407980a2002c411406386ea0146005873900a2002c23489fd11f2145c03c873300c603e452280f1018e274a078c33d0486204418640c78ee219d46aa811a80f71ccc0058a2c80f3018c399800b145a002c5078587143d01d608b801c80c701d4334806300ee185c3178a9d08e60a9a031c063020601d43348079067634043b883d100161ccc398804d06f238ac35b8b150ad6031c0b481650c063c1429b87130b8a179412a841504260b74381896920be203c1b989d280c7040c03a8d010e661cf48b68733001601d468085170e7a18cc1e88fd501e226ec334807906761cc417c8a9b101e204c1b98aab05ba018c03d8a0e81e31cc4399800b00ea340408185170e7a18cc20082dd00c60454078887f00f6283450b87650c1a1cba03dc07b1372304c51a411585f2274a078c63308020b74031873d0a2e040c03a8d010e6603c44ed860d094d03c640a87ef0c661cf428b80750cd201e419d8d010e660454506899b136a03c417441158c66100416e806307de1dc439e851700ea19a403c833b1a02002c399873100f6267c4dc8043043a08ec11e81df05b615ac4778a9480f71d942468aad0b2a361c30689a880c7040c03a8669001601ec35b8d071216018a081c10300eb002c3988a3f00ea0db408a81470cea0a440058a0e852301d41b6811506d2146c19081df088e08745ad87330a3a28c44cf80430696386c148451ba26e1dc400587331e8a0f5470a84fd0a3606c42188cc90bc914760058780888f01d41b6800b13750db633b836d00f1045608d807516b6002c42b8731023601d489b873313f62d9c8ce86d7022901d6005856b0182147400587330e6228f451f89fd13a61cf43198447115226ec10e80748a3b0f4452288f90a39149647a8a39085a274228ec42d13a5146e691806e8a2f1cc40058a3e80eb2f5c63d400d801a01d2016c02d0e81131e0168cca898b00340168e64898300b45b944bf801a00b4418419b801a00b40cd445d805a003422e44b9805a003471944b1801a2ef224fc02d001a37ea24ac02d001a2ce2247c00d005a2aa2244c02d001a220a229c00d005a1682020c02d001a010221ac00d005a39ba216c00d005a2aca04fc00d005a027a1f5c02d1055024e0168092802700b40068012829b0034016814c86ef00b4891436f805a238a1a6c00d005a3dc2194c02d1a3d0c46016800d1c9d0c36006802d17b10b96006802d09110b8e0068798853b00b47554293805a0c3213bc00d1d610196006802d00c9092e016800d0f0d) (ReplayFast.packedGroup 6 0x179c51e84d3141e156c099c1331481156e05b89d307a229141df8a3d09e222b400089e90952156c26ec39718a6137434b455b816e274c1df83d1148a134c50784f1115a2bec2548e39163e1ddc2f388f90d4610dc3a48747036e110417a89bb03d616046b3814689a712a41e88a45065e1ddc1df80b713a6179c47c853f006226ec0f5855b115a22cc58f8afb1642000458291ad13d229042c08e390b16134c22082db047217d4351895d0c3e34ec3a3872b0c32051a2fac71d0cc2087451f405580aa1a5a269c53f0eee06dc0d884370022384403784d31639162e3bb82ed09021acc809455b816e274c0058cf3148512a61e88a45016e274c254853d1e6a27a400088ad09e112a61d087770ab61a8c2c584a91479162e1df800b1486162c4dd8c15006219d44d0458b87a2291419780b713a607ac643455b8eee18021e8c3bf0ab61ddc30483d10b1617d4389844087a318243bb83d10ead18263bb83db0a7a1b34300c7230862180a2adc7770ab60f6c29e86cd0bfe10c4391455b8eee156c2c58abb0e2631d22c5c53d0a35156e3bb875719862aea26ec39900ab09ec13a80550022134c26e8684894f1a2c346861309d6142c25384cc89e30cbc11b43bf8016290c05b89d306860fbc05b89d30bce002c52183bf148a13c429b853f066e283c4f482f90002203c73f8e910b2612fa278c7770016290c1f780b713a6179c39d88ab150a1d743af85c50bfe0be4473885f192a06e44a684be87a3074455d43bf877e3a643b7904a877f3a6429e83da866f102c64143319e5a2912099c6070016290c197873b115a2c7c51e8baf15f623e45208015022a2e6c35e8ea281db0bd41b2843c816f02dc36b8a8113d20f0c0058a430cf61d741f78777065e1cec4598aab066226ec0768133036226841b3843e86630d942c541338016290c197873b11662aac05b86d70eb617143bb8677141e14fc79d80ed9c4625f40764127982628fa05bc3370cf60cbc0058a430e7622b457d83310ab6074c4d080b70a7e19d205bc00b148619ec197873b1156179c4568afb0ab6074c1e88383134222cc5558b050eee104c39290130d4622bc3a480b7147a313432b86b7137603b651f8c13148102de0ae8b1f061623e427881df052a0a741df8ddf103e1ca4395860b0c121f24093813301da450c05b44f182ba002c52188f91596189451f84f10cc2198c14e8a0f17be26ea2adc3a11e8a1d2429e86a320250cc60058a430662283c36186010ab51b0e17a8331009e0bb4179800b14860cbc39d88ab0eee179c29b853d00223d1403781b11cf60f4409a8a9e8c030bb42ed8331141e002c5218ef3096316ac4d0449b8d5e00da198c2f513760bb4179800b14860cbc39d88b315561ddc29f83310bb61cd43008a3f036e06c4609806f00222904269849b0a4d0cc60058a43000a0cc44d043378016290c204875f02fe1d7436b8c41145a05b4197873b11562a1467d833713d2084c36184b10022102c13d915e8d8729046f98735147d1af65c78192896310243af809102fe0cbc67d89e907860cdc3ae86d70eee12c451f821d13760bd40a081b50d6706dc21b44b1988212c233dcbf514890f464f48a850016290c1e883011d2119de0058e208ceb16ac50743318b2e28b2197c331065e287c0058a43069e05c2314c6c5051914b60dc8e151e8a3fb2197c331065e14b22c5c6d70b1514b633a89fc87e718143a7849e8663002c521834313a504260848a3a861f187c1878748860714b452142c785ea396211bc00b1bf105c65ad89a0810b0214181833082c30dac33982c6826316a44d041098016345452140ab87460bec4148827100e206418a838720ce0af40bd80ab029e04c2079c3a305f60e0c0058a4306aa05841f883f3115a22ac45b80f302e22c84542879517220c5461a8971051e106400782370152042433d43f380162fb452141c580022dc20b0c00b14860d5439d88b70f2a2afa0aac7fb05c103ce4f488ad000229140058a4306aa0bec1d18b21062a2e4445b879511562a1447c83f314761dac7678a410c5230d44b88abf06ae0714079815518b205843ea43f38cee002c52183550ae61cec0058a4313d20e8c1aa82fb115a22ac45b8b21150a1e545c8831507e60fc461a8971051e10644068237001e02a433dc0f705c21ffc3e346778016290c2f38558861b131440388111d861554186467580160d24521432f8016290c1978a0f000a168c4d0466f80163c4c521466997062912328c04904aa31b4113801101aa0482322cd9100dd061e17a843d169639f40c3897c88b7116c30e457d9a3235921fcc6c71762195c1038e3087ef44644cc422184420fdc1984171916e1e544558a8507f205c420d432f8016167c52140298a6e14f43bb81ef1e8a2d2c0c381b7121e00a2182c8ab07f62c3c5ae88b31556371430d8769037e046439583050f8a0cbc2be80f68c370d7c10e873b150e3b02297c3b922b10f464d089e9069e2eb420083010c3612fa1a8c5e916b9025631b82350616104c04a8b211889025604a86a314a207ac1a8873b07a222b452e8b1f0a5e28942cd8a490ed61d5c1d08e410ea514be3aa83a10a5d0f461a8873b115a2c8458f81eb120a0ed435883131c820c6c17e82ff0c4203040ad843508b215c4512409594a207ac1a882350616104c04a8e451186))) (q (ReplayFast.packedGroup 6 0x2c01a402d801600b2387c00b198d005e00580168e13002c5b140fb801603ea37ec00b202d1b4e00589408d9b002c6b746cb8016319a362c00b1aad1b0e0058d6c8d7b002c5e94173801605ca231c00b08c51ace005879c8d37002c6b2468d8016353a342c00b1f6519f60058b308cf7002c82b467780163f0233ac00b20ed19be0058dcc8cd3002c62e465980162f5230cc00b2015184e00589388c17002c4a24609801624f21c0c00b0701180600589c48beb002c52645f3801624322f6c00b140d171e0058a5e86fb002c1be437f80160dfa2d6c00b0ef116560058a628ab7002c50c4525801628da28dc00b145113c600589dc89cf002c4d544dd80161cda258c00b14a9124e005867c88cf27bc61c89ec883b09541b8804c81d3002c2098a4d14c628a42dc848f0e6a296c07489f3202e339c1fa83a5160e144437285ed0b96230c45e88c9022e204440b87950ff600d46b2841d1dda0e1a074c48f082601a400580e915ee2cc460040e98b8a3db446b8ea50ebe09ec0748466891f002c533448b8ffa0b0c08b44698016298c4fa8a5718fe271a224c67918190d1e0058f41068e281a218c00b14c6297c52a9057234d108e7e8873b115a1eb434589c314a62efc4ed405580aa1a62068c0d1017d105e072889a87a726b42cb8a38876f002c32c431d879e0c721bdc3011cc225c21aac19b17710a060ec828086631654133432f87a6191a191ce5b00d10c3629289fa860b03a403443038046009418d42dd819e0c62148c2dd13e509d61aa8e9284d31fc4420826708921a320b8c7551eb63cc20a2c56f028a11ec3168110826b1adc34c8b350d2e36f47c2413383c60bfc099410989e60ca205bc0b302d501a605b800b148601a451d85a9021227f40b889d3026a1ff41348305137509a60058a4300d228ec08489fd0ffa371460281170ff622dc3ca88ad164205c44e98355046a11a417c8b5d051e0b845ab4135801604d452141718016290c0348171147502b605685c682e3166c2d48171143d08de1fa81f3082e1f2c01b82871b8102c658783010162000c0b5409784d2025a004c0090f6501f62e5807d0eb504c64568afb00361d6a084c109016f02dc51f41098016290c0348a3b1a4a04246888a44821301a408489d3147623e427888ad11662bec5558c99180a04c451e8e391926127a105c6971b7a1c82098c131143e01a451d800b148616946814131801601a4181412787860c9c1918365041504961048a80821301a451d800b148604240028130821301a408440f38bd21d1a05bc0690016290c04cc7350ab101a604c89d300d2002c521859f141e162451680b713fa168c4d0866f116e1e544558a850692179c1fd8b5d0e6a28fc6e284bf005e05fc20f861b1d820b6c4dd821306d635ea04cc0b713fa03cc4f48331016e27f40058a43069201a421888f90b12167c5168a0f07f613141868811147e02645cb4069816e27f40348a451e5a27a4079842280d302dc4fe800b1486287c1a4806904ea08dc4568afb07f6236c45988f9162e01044e9875d0dae0a4419787470d460edc5558127024a15ac071806f184214f404384d714ea140a093c6a311f218542b580e300de2d542738bff1376049c263432f816e27f41db8a1f0bce23e40a384e722710a460058a43016e27f41fd83490bce23e419788ad116e0dec57d87951d4e1d2213ac00b148602dc4fe83fb0692179c47c89e905220c041d2873b115a0dec57d88191b9101a605b89fd04ea0e9403489e884eb09d4142800b148602dc4fe83fb0692179c47c873b06f722b446d8afb06f60612034c00b016e27f40348a1e84eb002c05b89fd143e0a44197806987420ed44e98069024a093413a849280d301a458a820716aa2f52197c00b14860d245ee42918016290c05b89fd069235244f44125865e002c5218a3d016e27f42f3873b115a2c7c57d80470016290c51e88f91482049408a8b9b052232da218c0b70861028e051828c890b1c7c2f9872088631714234875e88473c0c4e94411876a123c17c87e0826b1cec0058343148504ce2a5882e816f04d43bb80b70dfa04ca05bc0b7141e14fc3bb8133826a1b5c57e85f8816f02dc2088485001612b433e8133148a1ddc3ab851b0a7a1c9c2188e148823002c5218411182a12c2208c0b7026629143bb8757079204d416b842307a206542084423816e04cc522877708461d5a242c13512fa06c405b8133148a385428d43d18eee1a6c28d41338016290c51e81350dae179c197873b0eb622cc55583d1147e1ba409943d18eba06043028bfb01021d3c12540b7816e19a21dfc2f5090902de1e88a410eee04d436b800b148602dc4e9832f091628fc32b809d03620efa269c2f91d21122e197800b14861cec30681350dae179c4598aab16a6402431f848b0eb61d74254c181057e092a1e8c777026a1b5c0058a43016e274c4668e23148a06c419783bf8e761d6c45685c500023e544f44135816e274c1df83d1148a12a4269813514821adc27888ad000213744f44135826a13c20bac53f0cd61c7209ac55b026a28fc1df84a909a605d44dd858ba31e22ca09ac3bf0952134c0ba89bb07a229143bb80b713a6002c5218657013a1c7438f853d05e601bc1c489e9026a16b469c44a78eba0aec253455b877e1ddc25484d31c1e2c52269c3d1148a) (q (ReplayFast.packedGroup 6 0x2aba116c5c70d46000c1bc81b5174a16542f684f10e260be42f986a307f612240ef81d19a721e3a0dac56706f2000c20686a3083a11ec11686370eee171c005823904aa180410e8c1310fe205431881d108a601bc1578777085606c40dc84e706962fac148826d036a00443808cc90bf1114e0db842b888217f41f78a7883a31ddc179871903a2312212ac7770bc619b417a8639009a1bdc16a8254847311ec3bb862b04720bd431c86670dee0b5c63a42398c56077c31b847b08e61ddc2e38601043a304c43f87ef04721c7c37b82d7088210f40db81b91ac60dfa11cc2db05e608e4037833b184601e2116c4730cae34e404e81b1011a1ddc2fe86030df23cf438382f50a2a08b432a441d80060de4351847b1e8a3cd414887770b8e15ac5b48d390c6e39742e2892d1bee14dc6828b7d0b6d0de600186a306f1103600186a31a020de65d286b281072cd433682f5095e18ba001c0030f26020a168c2f5083a318215dc65d0de208a417586550e4212cc31740838106071e0058330834319b437b871f05ae0b441cb418385e2346a041c6a306aa020c0d084b10306000c15d85c70a3618dc1aa8c4d09e2002c2fa85950c1a17cc6f98c051926101c0728117023a212403d86a7077a033446188c5100e35744278887063206f40e384ec86ab002c19cca8105210aee00582bb066319f43ae42bb83f20a4430085c70c6e183400580030a36060c2fa821d0f320fbc2048407178a31c45d985470a8a150c2e4887910fe047408c802d16421eb440a88430f8a13b412e81c71d4213c403c80a1179203da001c003052232c40fcc00b150105162008c3080132dac292400383f216540a281a10962060c2fa86a300061cd432b82a317fe3cd468085c70be614940038c4d05ea199c61784f1187a04e406c8355073202fc40883ef081a03ac19c865e800f34045ff865705463cd469c8007081a102c4be822d0cbe145461e842b0e39001e32b8d3918ee0a8c88f83990272358a001c1f9034212c40c185f50b8e18dc0058003119e1492001c6370b2a1ab400380030c01001e351866d054630bc182875b0b8a16c2001c5730c1a412455587d70a9e17cc15d8003000e002215dc60d070621e43d6875b1be630142e285cb04c21e7c348426185760cc2004c60d0a9a00243dc88451b2a31c443c85cb0b921eb4130811c854711cc31741f9828a068425886a30aca1d520a2c5c7028a1e9431b41458546139c0fc8595034212c4351814517fe3cca0a2c1450d461d5461d8bb116d215aa0a2c0e102890a8e0d082a309610c7639a863683f3068425885f50b8e17cc35186ad0d560c742de80730f7e07e4151c1070f4507e62f685c70962139c5ad84f103f22e5431b41f9966a1d0c2d685ed0a9e17cc5ff86571a7218bc621847305460dd40fc80a7019e10b218ec5c70d561ab42f681a10962153c0c185f30d460c742738b5b09e219ec5c588c3100e0de4300866d172a18dc5ff8d390cce18bc0ef81f9029611cc18c80a7156201ca1bcc5ed0be6114a18ec1a109621a8c0838b350c15060e0d084b10f461eac28d8183034212c4351803505f213c41bc80e1063a2cd42d68a7308f6425c315820706e91eae2a7848f0e6a18dc0c185c70f4b19f46f94183806a0be427881a109621e941b381830f56146c2fa8c4b0f111eae01a87a520ca1e9e17c84f08f37195c3cd47a5834212c43d1c6bd0f433404305479f899616ba3cec75d0dc21e32140c39d0ba20a023cdcc130c6d1e363fe8b0f0239068630a86b30d4606843c6867c834306843ccc6370f2f37cc2e341a18342153c3c9c735091d1e3e6f986368f1b1db43a6478b8e6a14923c4c5990ab5068630a86b30a36344430a86b30a361a8c0d087878ad61e0e3c287830acd1e162d78c3300d11e0e6788b7d22f616c20d0c7550b8e3cc40d084158e2219f43af41a18c2a2c6c2b38d89082a1cd46388636833b06840ce80748db71b345ad8c0a8d2b183436d8ae88ca32dd460a8078868b0d241a28600888b0dc42228169024516ce17d85b283eb00ec24e80490a7e363c1788651055607d439080d5024225f232dc5d50b5d061e33181868b6b1a5425840398cb600e202ac98900a901a62da80688b6316c4034413b827601a226dc4db00d104de09b8068827b04f40344143828601a226ac4d500d1177e2ef80688baf175c03445d58baa01a22e9c5d300d1137e26f80688bbb177403444d189a201a2270c4e100d1136626c806881e30fec07840fb86d603ea269c34309a5061e1b2818688bb335c22e446788ce0a42135c77704d519063b586408f03328428d477f922e1652333c66d192d014e65d8052807f199c01f4435804e10d21bbc02506ed1dee80c85248adb19842b646718cb619c2255c6730955194e1b28652841f196c10742e985d212c2360c6c11abd1de67f385948eeb36fc2f64773920e0a421c9c3930ab51dc685f84b084ff09fc28d476f9eb2171a3b4d10b05211d9e81d85c68ecb463431b4757a1d20a423a9c95109611d06668860089671144259473d99c2180239cc5890be516be2d780688e6f3db403445b78b6e01a2399cbf313a91cc6390871d05da16b2068c03d01a1002e0058da48afb002c2be411b8016046a389c00b14dd01e600580788e23002c7e4441580161052081c00b020503e600580f8806b) (ReplayFast.packedGroup 6 0x1c4c03c805305ea39643bb82ef182a06e470a8f050c0601bc0ca85370e16111448782531e32174c08242ab8372385489e425f85ea2aec3b683da84ab048c029833b00f21c4c17a825504b7012433c88550556096a12ac45900a606362b3846282472dd412a84f0816b07944234071963e2bec18740538d6e097c03c80b506862dd4029871306763bec58a81230ca209944e484010ebe1cd40384123836600fc3368337031a3ddc39a8ac1094632043c28122831b06340ca85b084bf097c13f80b500ee2dd212fc75d00f20b741c9867304bd0b762cf80b484cb2c540d983c70bc1097e05a834300f210044e48b7500a61c4c19d804905ea2c5401f825703660f1c6eb417b8e6a2562094c04916a2103c0948011003205a46eb40b580a6185403c8713067613c417c834109ce0bd43638b150d921adc2ca81b307e2046c0a584e70be61a8c11a840d066e0a441d58bf1210a35ac3af88c302f6097c13282630eba2c3c4038117023a1a1c3dd87d9109e07c40de80b505b910360d982f50d4610ec2218c15078e1bec3af82910b8a1c446b5840d04ba1d740088e9b0015103e07e8b50881b06b43d880fd055a378c0cb43f9809219cc26442ef85de0ab429543dd8b3e0e4a1edc3dd0c4d09ae26f85ae80a701e438982f50cda2c5436486b700a60f6c27885f5068209ac27343db80f21c4c17a8b75068609ac4ea4053823601e4336871305ea02440298b7506860f6c39a8257060d0f6e38981b3067627445958b6b07de272479a843a80a70cec278834109ce06cc1f8805307b50fc61f7840108763cd414843db8bce1c443af43d180de04f42d843c989be196a1dfc4d90b5d0de63bb83db07ba0f2455d853d1ff63bdc70e83d086b3167c13f43078b4a0e4a171c6d710f900664ba801885ab137c34b42cb885e19e417a82d504ae1bbc01f42c98cf20bd404885351e5e095a146cb7500f21c4c32891ab0076145c217423b86160d6439e41d1866e0e620dacc2f02eb0c142d8414585920b5c242412587fa092a080c30705c502fe2c38524813b175c2ea801080a3175c04e40458eee0efa001c0030d4606d405f805106f22e0c2ca814502020fc427380450eee0dfc04e81250a7e05d439382cb0022175428f85ae824b31343008637043a171c2ad900910fe1fbc15c82db0249011662686010786171c32b866b051a18dc2ad887f043a1fbc0e8806b00da0fc42738043069608ec0ef832701ce011457543f187861ddc0dc836706f60cdc21f42b980860d2c11e41d18cd61ddc09282f305da01bc1bf81b706f60042092c3c303a61b12080c4f100a2000c05f8379170616540a285c70d5a0e0c0da851b0be61a8c15c83ef024a04042738c0710122aac443837f051a027431b860d1606150c29285d30b6207444c6871b0c8d0e3e83d84fa851b19b4146437f8eee175c77341018eee06e41bd81010022175c1a685ff0a7a3cd2080c1b90eee0bb470a810086f714dc2ea85fe824b0ae4204840707de13c40288003017e0de45c185950eee06d42e385f30d460e841de807b022e141409281b9090200441a6c143073104963bb834d002204940d8837f087d0d36176843d06fe0aec0d042b9800601441bc8b830b2a05143ae428189e21ddc03c83410cda0bd42738cab066e30520ecc5d30bf9074639485470a8a16bc2658691057207342d34051817e000c0288f2d0d65014602887130cfa171c05f81b50a36000c30a81d11e5a16520e8c4f105f217b42f986ad0d5619ec12185d9085a201c6ae801f019a0d32029c7350f1d014602886a3017e2cfc359867d1cd6014c33e84f908e201a418281ff1a721e62029c5c710d61e3a028c6a3000602fc59f86b303a207641cb8053073a14cc028813d060a01bc26a853d08e2140a0ecc1d10d4602fc59f86b3038e34e443581d9050204f41aace3d0609074635180bf167e1acc33e85c7040e074214dc29b05ce103a116c481002105462038116828b000c3bb80150b8e17cc35186d70016195c04e871f0e3a05b4179853d041201bc0a5807a824b19b43bb82f503622ccc58540d78b0e156a05fc0d70b2a1acc05f80350522000c2e386a3028a0d5432b809d045a05b42f9872f103a0dec200838f070e0544092807a86f71a0c5404145800606d428d85430a4a174c39482910802035c2ca86b3017e00d42e385f30d461cd431b800b0b5e16c4265812b028a0dec0a5807b033e09941c788890d210dee764837a828b14f427c8ef30c5e139c33681450c010dee11c8582828b0d2c0a242af8ba616c2146c79b0c0109561a084e68473115446f40d7817e000c3bb8cea817f02fc38984f1052217b41f885c701ae1acc2ca86150002209c102c5950bda17cc1218df3100e104206bcba7000502fe00180bf1e061aca05fc2910b8e1a8c05f8d3901ad02fe14885c7017e035e2f683f10f1d02fe2f68205068a07fc1038291036a146c00185c707f20954146855b189601bc06b87350a4a150c11c80eb027602fa146c1b50a36161c3c542558b2a1a8c43585ed068a0fc42f984710e6a01bc292814b0a8601ec11c80f504121d7211cc37b045b1a0454041b58d460de411681b50cae34e415181ff051906d611681b506f21a8c11c803513ce2d5432c83cb079a312211cc22d0d460de40da86370bda2d543008345043a18dc2e3867d0016))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc542879513ca30646598c3716d6100c74f85110162045c0d187fb055503fe07f8105038d07a630386a903d2187a07fc0c504c603fc59b42a783fa0cb207fc26301fe03142cd8e8f16cd098e00f80ff054d009e13d8736804b009c011802517a223820b1c73911e9041600f80c50f2503fe39a801f0ab1023e5908e71105d007e31e876b1c2e058c2e380c50a36007c31b800b1e5a023c01a876b0a86041470380fe811f023c292401f82c612c438485c70cfa031428d85ed0c763cb43c580350522150c417882d0e5e203c401881d1e0613c402983a3172e2f84694891920ce0e1c00f87b704c61f943e641679d2209120b1c163011f1dac2e9808e82c7059c0b14319944e181c51142efa36e16c20b3c53f0ed61d443a68abb02ce180a171c1430bae16c2155c41f122a106a140c5d7002109fe2cf8a14844b04ec2d8411189b204420ecc4170dcd05de47384be82e3174c2d74163818a302a006c00d023102360468524818b03140b181770d7e2cd20b1c22502c613c42f6817105220e8c17d8641018a05dc35f81d9194e30ec13f84730c320a0430085ed07ea1a6c19882a9901e1b5c40c8dca85031afc33686671cbe30bc09d81bb0b6236f47a8873682ef05c43c34163818a1b1c59a82250c820a040b880c50d8e1d542ac8c3b02c617142ef8737096a388c34c826f02ed058e2d885af02c6231a0b8c0c50d8e05c2140c0c503b31b1c5d88bff0eaa0aa40bb418b890e144a060c0c10ac50316062818b0bda076414883f50fce159c235856b0f0e2c6c2d8900f0176343409b8bfd04e60b8a0c5c18b03b244fa0c5c0c50502159c235856b03b21e1c58d82250e261cd42d8900f0176343409b818b04e60aac2c1887d063e121c36b81dd04262a0423341d98682031411281d905dd0a06320855883b32c6c2b58f3101be0aaa062c281063203142ef8737068609ec0ec86b909b23cca1a1c319018a171439a88b086831ae43aa8f3106731364034832b80aa050c71142d5827a0b5218cc6410c310c3e2e980c4860f32e42e280c485df159c2b58d0505810b760b48163058215ba16ac2c10acd0ab642989fa844b089415642c9930a1892156c2ad0ad50b060348cf10b610ab60718dd10f050aae55d8754854f27fc4058b66853f136c32d428d96b61b32140c56b0ace36243c2427f86d215ba129c62900dd08962b580e312620f3c1ef84d90f0907667118f1e83672d6c1a341ad868a3da42f6419780162fec31b418d8e7622b44598b1f15561874709417780de15ac0b487548247365401641059dbe0a4207fc4b10cfe000c3068deb08b2063206ac0530e7503166c585ae811f1d343a882ad0b5e16c455b8de2811b161c28d40878d1e1a2c36f84cc80f33cfc043406b89b21a7a029c08d00d603143888053024601e43898619011e0b2c2178637173a31c434c85c6818b0234389833b00f2048c16381b9182a0de42ca84f1018a3cd4148800110f23fec029877d0ab61ddc035852501fe360431c86370ee22fec005811b08fe161c2fe851b0bae15c488480d481ff1c4c03c8123037230541f787770dae456c3b140c58eee094c7c9406b8e26048c035807183721ddc0ec406b811a1c4c03c812300a606cc03887350c6e1b3c2ca855b09e217cc2fa80ff00d619b43b88605180a04140628ec51926047401b8e390d6207b43c8411b89c21a5a062cec51932324c17c86051186213c40388710b7a0ef40a58c050ae6047405e811b02ee0c6456680c50a99046e3f9867f1c1603cc1488401058104160968a77175d01ae17a806b0e4103fe36b8e230dd62a040d680fd05220cdc2ef819680d70bd46de80ff00d614c4082829115021b5c58e410585ea0cdc58e8e230e0a330207fcdbd18861c1434b40718e6a02340058339011a1c4c0388b650b2901c6046800b0c6e1c4c001811b09e2014c03c8071096219b407f82810be903fe03884b10eba31c419585c501fe2f9c3a340ff8b72041428d40718c1a01c443c80ff201106ce03c871305ea023402981230676023c33c82cb085e09fc12b8e190e422e7411288a1059214ec0948f190d32002c5408397052104a633c84ab1a0201bc0d9812884ff06b42074251973a094212fc4df066d09560828bc30b5d065e0a1819684830acc4c4869709be138426c833700223cd409f41b5993216f4433419b8de60b52047c03f011e0b2207fc32b0eb903ce34b824d09b201ba046c0f3011a066c07f86d700f2014c77a871283370d0c03c8679072616944ea80f3024603fc03c83430cc63bec33c871305ea066c36b8053067606e472c8e1503c201bc14f8d8b0d39066e03c866d01e601e40298123054630bc1534105854606d207fc0f30e26023464e8650811b01e438982f50686048c11a89d501fe16941c98679085e090439a8f151c32095c0eb808d007a035479440f384fe0d0c6bf827f051a0f72029c12300f21c4c19d805305ea096c0798393068604144ea877705de0aac1ac410581e601e4389812300a60cec17a825b060d03ce08285f50e2601e4091833b00a60bd412d855b01e6166413f40f38e2601e4091833b00a60bd412d80f30d7610dc0d980df07e21d7c2e288a30b5d03ce38980790246097c08285f504aa165402984f10be61dc4351811b196e21cc43888c5033603cc3ad425386f60cda082c1230676) (q (ReplayFast.packedGroup 6 0x5218bc15d0c3e377c14a818484b719848c8910d009625f42b68c5504a30bb4008417b8a7e198438e41698e6a0eda047c7351815019e39a8a308033014c033801f02d217b400c80e9011e071a033c01902d217d428d8789003e05a427880190a361af424782f9082616542fa85b909621cd431b860500ce180433c82f50596096c02483711c3209440ef8699000604540bd88c30aaa201c18b40678c0a2f340f580668317007c81e416980a600640b489cf1446007c5158a2111e21e4c512873b115a22cc4558afb15562a1471c8c99180a0f6a0b4c019206a00646bf808f0b36292400f86050b3623f4527873b115a22cc4558afb15562a1471c86a70e9e39cc24f408f80321e4a031c6e9048100660298018807f4644273401980c612c401f86370c0a146c278818b08c6006417c83de8033146c2ad85870a4a18dc362860509e21ddc17c840d0c0230542f183ef0742023c4078333183605a400c85d3109616da199cf4d01d60cca1efc01f09e216542f6867b07be0c5443788030aa220b21efc55f0aaa39b45c5418b803e0f7c29f8063007e12c431b86050a3613c42ca83f108b2154c2b0855d105e20b443c88bd10062e2c18b85ed03d61804018818b00650fc600f83df0a7e00fc03184b10c6e181428d84f10b2a0fc420686010cf2012401d840f0992121c33d83e708a210c4047848310f21404757863e881f096c3be440d8c0a07ac5738aed10da155441643f1803e0f7c031851b09e216542f9866909ce032c1f085ed0cfa027a1f0c53f0eee174c2fc43df80c61e9a12dc2f506e2096a1e7c5bf08c903361de85c1019a21ba11dc3bb03da321a032cbbb176637cc15f81e280c700fc0328a2300c608ec51289cf1816014c00f8a2b11e2179c39d88ad116622ac57d800107d62aac5428e3913ca289c3a783db063f052c21b82638ba6098a11dc065139e00fc031823b1446289400f8a2b11e21cec45688b311562bec5558a851c721d3c18f872d037a0f6a18fc73b1f6222b211dc9cf04760c7a0dec3bd1b562f72032c065037a37821c9c5b1042b04f421b832a837b01940de821484ff155421641bd803e295c48085891462168c4d2823b0e762c5c2e991ab079d03562e9853f1a9617ec2d88777236d019601f821500ca041413f80d5115a22cc4558aab150a2bec3538e39163e2d0c1ee4105803e45e2032c03f042a0e4c0328105047600fc39d88ad116622ac58b8b1f15f62aac5428b431c721a9c0de83dd8c0a1d3c1edce7f093d06f626291911405041600f8a5d003e181448885730476041c39d88ad116622ac5da8aab150a1d3c17c882f0a8e06f473f810480cb08541c9823b007e01941db423b8e2608ec8d5803b085e145c60a40658a7e1cec45688b3162e2c7c57d8aab168638e41ed91950c0a07543a780650b121dd44dc8777037200c428c8448876f007c1db4393842a00fc02983930e7622b445988ab163e2bec5558a85168638e43538e7f0b460fcc4d34393803e2c22188c53f1a96180c25285da842b0e5401f89d912b2014c39d8ec5115a22ac542821506220de6029853f0ae6179c2e991ab15160f8c21b875d097e1b5c47380f31da50c4600f8afb163e277c6e989d7002a0454186c55d0c3906a63bb877d05ea00c435184370dae388c0d487de807f1cd401f851b09e212c436585250a86161c2ad86610a7e0c343748393003e146c29285870ab616542f9860106d21dd433e849482f720b4436880302f50c3600f85950be61c2418891910bd905ee41c8622807f1cd40bd89cf00a6288c36581071816198429f803f0dd20e4c00f84ad1456273c47889b70c9a33cc45688b3162e2c7c57d8b21160a38e42c08c89098a164201fc01f143a302c5158a2311e20c6400a8bbf136e01242b6803f0eea0fec18885750ebd05ee39a801f0b1205ec02983790dd2302c1db8a3111ea0f6c4dc80310eea0c341da8be287b707ac67988ad163e2bec5908bb51c721a9c2c08d99003a10d42d043cf898a28021c9c0490076132424c83e7189e120a1bcc6cb02f61cd400f85890bce302c81883b7146235843528bbf137201242b6803f0eea29fc46188111cfe134c1fd84be86870f1c1a143698eee1ba4330853f18aa2ea40b782ed00de06dc661837b05010d6e00f8a0114ae005453f432d865a1af21acc5c90dbe1d6a00fc6cf003d0d16258851b08c63b321a1c33708810d0609e8ed8865b001447b423984720c8a18fc99d06b6273a135c737028709ac2d881430021068e2d785b115ba42d20bbc54b029104462e2879e820b1f0c08e80f70c6503fe4f1861e818b0d24580401f818a03fc35c81050346044400f81771b0619b461788f30c5e11b462582878cce04ec88d85b082ef007c062877282231ae41f086d1022231e2082c1050cfa05dc3af41a381fe1ae419c88d501fd05de08281a309e20be4029867d0962031428d801f0bea17b42f980ff0b8a1c442e485cb0e6a18dc302831f052215f41d18177103620a41c3841917fa0af414384b902a90c7e35c8263865616c20d1c1050cfa03fc402875f0b8a0efa0bbc811109e07f45f54105803e031424785730e6a2c041a483fb03461dcc08283010b3629247898ec502ee22aa0d1c3fb01fe1ae43ae875f0dae171408d898902e905de5428176820b28844fc8a250f020fec1a488ad1156) (ReplayFast.packedGroup 6 0x407789b11372033c6f740ef8e7622b45eb800113de033c3b2409380aa009401180191ba6276439d80931392042c4e8810f061e1cec4598aab11560204542837901dd043e00c88b31556008c4ec8dd30eee0c44249917f0dae2ea479a81e9049a2dfc27e410b93921cec4598aab0e9e26bc4568b1f1b8e238408589cb187e127c0a588db086e0fbc19583391c9601ba085cfb51392033e3bb82e31a9633bc2ea84a50021024e01189d90e7622ac4d78a8506a5019e3bb831080b715242a581491a96063c3f34055804a008c2f380190a9e015400a8fd10e762efc45688dd07d6270a02ac015004627644ed89af1df61cec7c7875b084622b410d8217163e2bec3d68ead11a21d24563875d070a211a012c01f0046297430289c713be179c00c873b0efe22b445988b7163e2c845828aab0f2a015400f867f14ba271c83f8ae709e618143a780810d46277c2f3854f004a27d402d8a0900ce30fc1318a3880cf039444886b507620b7c4b08219019e043c11f405b803e277c4e38a5d20fe2b9c279867f004a244420982f90125009600f8911004a349c1944055803e2974302874f0102244482c838d0eb61d746ca81810266092a012c3a91a81008e012802300aa016c39a8a6c80b7016c509859300cd016e00c81f503cd0156011802500b6015404c40a98e3a36f434b406393fe0fec12140558cc6015411b82e312fa07d405480630e6a10dc19184df1be200447bb8ac88153006400a830f0d9a0be408382ad076a29fc608810b118602a440883fb16ba1d74587817f0aee05aa0fac01905c625f433181f50a7e02ac2ea801104520bac327837d04b212dc2b3423780320c1c0f3c1f50a7e1c0c3f380ab85de17ea02dc05b003e1cd43bc405b80aa0094011801900b61cec45688ab150a0c3c00f8a090c7628e40f38c3f0852181c269824480b7007c0fa873507a5015e00f8a09122227d487182fb07462ff46738b0f015609e45cf841b056e12e43fd82e100ae016c1478db9046d079e00f8a0903ce28e2011c01f004a01540118a57140209045888a7e85030fec2084241803e295c14085ad04810a0600f8a57002a1a8c4df8063071227b2120c6a3002a1ba434c869702de19846de870d05a505be34c816f0e3e0b1417b40238e6a008a0bdc01f1a7d008e01285590e6a008a089c1130505008e2f380550032153c12080230e7622bc4568b1f15f6335c53f8e390e9226cc2c08146804700642f3854f0d46005435886af00c644bc7698bdd098606f4011818481b71ba434c86610a7e05ec39080db1dc9090600f801900aa271c83f8a3904821dfc164872b08b22fdc2b14241803e282439d88ab150a015423488ad0d46018c58c81e788520be45ae90d310bd018e374819b02360acc4c4828102e9009601287350ab2018c0d387350e7622b457d81e680c70f6439a801f2049009602a80250482360c4f6801f14ae0ccc523873b11562a142ac806314a639fc098c01f14ae1cec4568afb0e920eec3d688af0b7a16ec48083590262006c2538f888483007c4df8a570eee096c509873b071222b44f68afb04821d241d085ab134a06e46fb837b09020a02120c6a304820052012c7350049018e031826b0d7610dc205827b068100962ac80550e6a0092120c24105661bd4060c5d70285009600c85e70a9e096c39d88ad163e2bec59080250562000471c80c10e8e1d240a385811bfd030600c86a3002a1ba434b82411b1226c42b78ed301810ac600f825b2049079e3bb874907420f642f186cc834f198c35180150dd23bd209fc13f0021033e02b81e705be2b6c18d842105fe069c3e980ce83d31ddc8b085da82cf056c0ae831a80ab07a411a816707c601520fac53f0cc601240fa83e50991015600f89cb13ae23844ef873b115a22ac46d8b1f15f62a140238b5d0eba2c3c2e286d7056a22bc0428c9b139216c409e80551bbe0ddc30f41678cc608d417a816684d32a04345828b0539059e00f841313ae23844ef863b0e7622b44558b1f15f62a140b387470e92057415889d50b76324c1348285052a0eb4751861f1392276c39586e909ee3a44120806f048a04f419183ef0d263b62158c01f13be1cec4568afb0e920e843a388ab150a2c7c4eb88e10c7600642a785e70eee0c5c3958d850c0e239c74886e909ee09140b7806f07de31d2134c73b11562a144568b1f006e0a743f1830108022fac7488085044507a600f89d7135e1cec4558a85115a2bec58f88e113be00642a781e913960f8c0238b5d1e561d7458788db0b8a1b5c15a88af0e92326c89785b1027a01546ef8317006e1e346348269056209aa02acd85086e015215aca850c76005435286af003a224c37382b11d22050c76941e9803e275c4d7873b115622cc58288ad15f62c7c47089df0c76104c0b388af0e920e840ae834d1b0627544e485bb19260a7414a81e9056a276c12286e907de090421b813d1d2a0c8a1a6c01f13be275c39d88ad15f61d241d088af11562a1458f88e10c7600642a785e70eee0c5c3958d850c0e239c74886e9048a0fbc20089c904820d3421b83c9002206dc2404167803e2a144eb89df0c761a8c00a86a50dd209044e48ed30802239c0b34269803e277c39d88ad15f6011c09688e1115e16f400e80370ffa1eb458f89db111a0d643ce820907fa09a2199c6a300c6))) (q (ReplayFast.packedGroup 6 0x17d42a7867f004a01f60578215066e177403e4025803e181427885950be60a4417d8001075621e43a780811d3e046403f811d0f7e1fe401280870e9205cc64388c3117a382c4278817199e053c41b408787560bec3588027193216f445e886f11da205c0a7820c804b007c2ca84f105220eac2f98025004e1d240b98c871186030c0f6887108b9009e358849a804b0eac17d85bd019221ba011c01f0046009452889d714ae009c0438fbd1fa2294c00a835b118a221c344811118e1021e0438b708127142c1254087803e19fc01280271402275c52b890115f62c845c58a7f09ea16d4684815b052e131a013c027004a008c4eb8055003e1ddc52b873b115a22cc0008aab13da01647de8ff51c0e1d6a02cc215015e097c03440558eee024a013c01f004a295c013902f1402291c00f807314ad009e2ac8025148e007c0128a570046294439d88ab180a275c456800113da2a142b984131202016404b82151e6a365c0c480551d8a239c3078611023a05240538087004d016600f8a571f7a294c00a875b0b9604c202ac01f004a295c39d88ad15f6008c52889d70032153c0c4805507761d2414b88ea80ab007c52b873b115a20bc4558c051d8a2a1447380bd1b26045c3e8811d0fb61ef457d8c99116a21a44598aab160a2c847c482770b761d1c277805503e2033c5a04055837e087411e85f1066a04340d24025804a008c02a805913b2007c52e8a03076a2924039c35117b9016602a802500461cec4568b1f1686007c39d88b3155622b457d8b1f0c0a01644ef89d5139603bc3fe83b307e5016600f8059149e28242ac87fd0b5215cc39d88ab11662aac302874f150a22b47d8872d07f61d7405b885e80b3016439d88ad16422bec64c83bd13fe2f7401781eb02cd016639d88ad15f6181458f80ef11562a144598aab07b9015602a8059012a01ca059c6af0b7622ba04ac73b115a2c7c0118b43012902be10a8dbb012f1aec19c40958e7622cc55588ab115a181458f8afb01de2a1417c81bd07b9021e27085c50b6d01ce01289d500b2008c39d88ad163e2d0c57d80550c2601cc6d785bd139204543a583a1042a0e642e883370e6e01f626f85b680e7181439d88ad163e2bec07788b31556275464983f280b301545b880590032153c011802513b2156452485730e7622ac54284d315f638e4482812d193202940008037112a00746c988410fe21eb458f872904ce01cc03e86a5197a3a8c043845b052501ce57d8e39120a04b464c80a5006e364c3f180730f7e0254111873b11562a143e1872d066a02cc2d480f6812b1cb4067856280b3008c01289d90ab22924482873b115a22ac57d8001150a04b464c8e3913de00dc00e889505f220bc7e886070422085403e80270b92134c60140278eb63a9436b80a709c21a8401385b680ab007c2098025004600642a789df14ba293c302873b115a22cc4558b1f16421eb45558a850e9e02042ac857300aa1cb479180950706239c05e80e500fe364c42487f904ce025c33f821500b23ab4225854d015e02cc699885f07420fbc6cb839b014e09ec27087370b6d016639d88ab0c0a22cc555874f01022a1439688e701ca224405e88210f8222b458f8b211e461ad402c83c1062a033e2d48836812f007c5309059071a11342764095803e297439d88ad163e2c8402a872d1e4622cc55588ab010218143a78a851032293c4fa8e9f017a01fc3e787f921ce2fac67d8df3043e025a02ac01f14ba1cec45686051f61009602a80250046006404a80cf0e7622b458f8b430e7622b411a85e70a9e00bc4e5800107d62784502810985c608542d885c50baa1d7c2e18010805f1cec4598aab010222b40ea8605163e2bec07788b70f2a042401783ff11b615fc15541098c0a1d3c04083f300fe0ee4400824f17b9033e04a805516e2008c4ec8a03076a24142f380190a9e2bec0008b9b1c7229fc5c589ef14b21a8c357818505c6052c71180f2812b025401282f50eee0154011873b115a06a404981090002033c7e341098e7606a454440ef8d621d2414a861e819f0b8c10a8e230b6201a42fb85d509b234f2019c777019d00c629f8031178200ca067c5e30bca3cd204ac055002a008c7e885e70032153c04a88af0e7622b458f8afb16862b2c6ef81930e91025602a80230032153c48289d914b21cec45685e707d5024e2e98df71a96068a02ac01f0046297430289df004a08d42f380190e7622cc555808100aa024c00f8a090cfe1cec4568b21163e277c48880cf012a28e42e9839300ad0256302873b11662aac3a78081187e0252067c01f0c0a244417e81e5106a09d41898acb0c42056408440958e7622ac54288ad0c0a04cc61c82f906de20ba049c01f0bce2974302873b11662aac040805501de007c2f38a5d0c0a1cec4598aab0102015400f8a391baa00c48868e2280ab007c52e873b11662aac3a788ad122241641c6875b0eba06041258c730265009601280550126008c39d88ad15f638e458f8b43116e1e544558a8511662aac0008019019e02540878155136226cc18f83b5173e0fca0aacafb1c7200045908b1f03d615044f0831f07b9043e302874f01022f5c57d8e39137226cc61f8b8b093e045c0aa852e812b280c4e080951715042e3bb8e230e3a1c7c29b8250819f033c077c77706220c3a067c73b115a) (q (ReplayFast.packedGroup 6 0x1cc00c40898d6e022419c8f348113085403f8d970bba1cdc0af83370dda0b62039c2f50a3617d4336848f0b321af42ad8371085e386402481d70466024409484770b1900ce00d803300e629244ea89ff11fa030c510827f01e101ce00d80330b362c044e780cf076a01ca019c01b091e00cc00d84330b36022440580190eba0fbc06c40f3833e087c32340d985ea19b447b86bd06e2095c16582650122063c29d81288113006433686b7011103462b984bf07de031c376826a818f085462d86990d2e03cc08d827b09be0f1c09f408985ea23dc35e825705963a2a03fc2150b6e137c0e840338066275406181c513d500ce00d8da10ee60714011c59b019d006e00c8033022217cc27886370036180401185ed00b708742ec402380660064278801b1b061374148863700fa171c001800b0bea04442b984f10be6153c011401b8bea006c2f680630522137408c8d01038e19b435b8bcf054611ec02d406387ea2cac03f401b89ba018c1c186370bea17cc088854f0ae6340400d85c70006002c011c60d05f230146498df302a2101c05e802311862314403884f110e364c345826105120eec189402399320a640114063852207e433686b7179e30bc151847b050d00ce0198089018e275406188fd13fe26f40308b1700c5031e0198d830112031c00c811901a2340406c404193b6436c0208a0481b31dbc2d28c6e81a304d436b86ed0eb617140a140c7810e44bc4f0807313d502260448558815342dc52440898066360c00c808900fa02a45248a4b137a02b62c5873a81530064044807d1a021cec4598aab0ede16943a08c13142902264f789b10e7622cc5558c1313e21adc59a87568067156400c8d010e660064680803302f6030a019c0190066046468081c50eae159c680847b08e6016c0568d0108f611cc02d866d18860bc404f806e80b719b435b80a90cce30bc711813901b20222019c03313aa016c5f9403380660064061856708f205ea041c6b7041500ce2ac805b003200cc17a866d0036159c23d8083009a027c58a8c2f188611cc23d8f35013e0c141cc806f084e22fa056cb15013f04f4160408383c2199a00dc2f50cda1adc5e7801b185e0a8c23d815f1e6a199c09c80d107320134213825880b7340400c40339a02071487440238a1e007200dc6b70105006600d80230bda13c400c81110be6031a00dc023013e149402d801b0eee00642a7802309e217cc2f384b10222171c1f58879101e1fa4001823b0e12104c056812f05220b8c4be80330c0207ac8d68c8710da21cc44088c5182e051c27586890d1e1b8436f8abd188215242a582771c0600b2019c01b0eee008c278803305ea198c6c084e709fe02bc3328f3505420fbc74d83c4825f13c408882fb17e2230c45e857b109d02b62e38637032e31c4703855a80b7027c02d408185c60f2437a8011066e2b2202dc05b0036008c27884b102220da402c829100020eac4078081190e077c0f586010cc6064c16840818dd212c408886a3034e1a64300825d125210044018817154d016e00d87770cfe008c29284f1096218dc056805b00b20a4202dc111047618142f982fb00020eac5f88879190e230c45e849101020794438884f102e016c30e85490a96156c230812f0fea080c89840ad804618dc2928023022212c435786b10c0a006c2f384f10032153c02c829105f6000443c84910102055c30081eb1252100428388030ebe02b441685790c85055e01184b1022213c400c801b00b20a4400088790102181424883ab05f61abc35886a30bce153c17a877d0ab62fec24686d70c86046c809853d08fe02b45fb886e815b0444278829107560bec2f981851a62054c4018817105a333c33a85490a960734202802c813f006c012c73500a9006e00d8023082a008c2fa801b02321cd4012407f8ffa04442f982fb00022ff41fa8ce7101e209c288880d013e02b40b540258046044433d85ed09e212c400c854f0c6e00941c1807f0006171c005818914fe321c0be8ac51586230c0f2887b0102211c638407f822219ec27885ed022230143fe807f17ca29fc64388c3119207b443d87950102045c3fd82e10cfa2c3203fc5ed022217cc03f85c5072501fe35786b10d461ff460287610eb6122c0ce811d0dae007403f81b5119214a43ca815680ff38e40968c99006d006e011807f0a4a1c442fa84f1096204442f98cb3052201642e387090036230c45e88711d460b0c3ad81e50dbe0be4620882d023a15240bb401b822212c409684f100b2171c0be85f31932006c00e40258522345c012415184123af408b401b9926006c3ad875d0b92054203fc023003212c403f831c8327084c5f5401f803e08120c7c01f0e6103a600f80e88313007c2184103803e040a0b9c01f0851059e00f83e882b3007c3424155803e41620a7c01f210d052600f866e8267007c8734131803e298208cc01f0b59044600f8594821f007c504410d803e277a07bc01f1359033e00f8a2a8193007c52e40c3803e293a05bc01f147102d600f83ec815f007c36a40a7803e295a04ac01f138d021e00f89f480ff007c2fa84f10b2a17cc31d860500fe000c2e3800b02fa2a0404388c3118a21c443d8887197a187c56381ab010202d43ad408782fa04b464c803718e217142e485cb0b5e0474265875d158e0afc5b7888480ff) (ReplayFast.packedGroup 6 0x175403f85b117fe04f41b9806e80e714fc4be86570126012c1078c4b00b60dcc037813d064601cc2d840939a0225f404980110576193c35b8b150d9208e2049cf210baa0a7c113817480cb0b8c0318065012601de4be8657002201dc030873500fe027c09e83231be219547bb81db073d027e32b8b15090a051417382c5016a0e5a049c6570baa01fa041c2a5053501fe2d885af027a0e3a03bc7350cae01dc00882290576197c58a8df1064501de2ea865704aa16c409e8b1480cb25f403180610cae14fc338806518960dcc02d806f15160c8c039c5d509c9019629f86570076012424e84c9002208a415d82eb0c5a1b4a030c37f0eee195c4be8065036e0182032c7770cae25f40288061962a1c7438f853d1d0d01463bb83c706f608b201fc02b003200fc39a8a8d1a02018c366403f80560064028803f016e01842cb80f680c3018c1db403f80a2001c015803f003244bc03086cd00323404334406180c2302c031cbff00ee15ac69c8b9901be286a030c1070cae179c29f8d0100c21adc0cd80db057600442eb893480c3373c00088270eea40c41fa827908362ff43708b0f05b6053436b8e852109014639a802a807f1cd401f8083181500fe39a80191a021b343bb86571bee01dc028402b800e0064039803f070600ac08884f10c6e146c03185ed00c2149406385c70006002c3068a7f11862314346888705fa06ac61f81cf0eba098412e83ef050a0e5c1cf813d01690186015811100c619ec2f6863709e200fc00385e70ae6174c04f85c70006002c3068a7f006623144138887173e1d743ad868907fa024a020c60d1a3a00ce3d6807e805701cc01589cf12b200ac03989cf007e001c019809f1df61b72019c00707c20e52015c073000e006401980cd0056465c06880410eea1cec45688b315f62aac0b186a714fe371426090308083179c47889f9143a289c02080610cd226dc62f853f0cd602fc01d80490baa148c29c8a8b030601ba020c3b5115a22cc57d8b21155629fc5c5850f187e13d40c2815b062a0bf417f8064805700cc03980190c2a01045128a03019224146668243085a201c2af828100562e2a020c0cd006601040aa807b82e61d72020c73b000e01cc01f8033019a46642b983830bce22b457d86a7116e1e544598aab0f5a2c8458b88b101b20ed453f8dc5173e0c0c25f824b00821d64285850d0c1a143c03d832f0d21036645588b1115a2bec3538a8511662aac4748a05203e0be426983910a1e376c0e180f3003903360038019007e031e35b90f301830f240608010817f14fc224409f842a0aba019c073000e00cc512809f232900ce00c8007007e031c01980bf019a1cec4598aab0976304c8d740cd80e6001c05f8082819726dc0568a26818f1adc1e48337018e0b8c71140bf80e6001c04fc3e100af01c4362403f80e6001c2f3801900ae13c431b851b0522027c01f855b017e15cc27882910222179c000880f05f61004054ca8111ce325425f409f8222000441383ab05f617cc2f680cd05ca0fd45fe8b9f08362c3c37282cc807f04441d5863707c2027c29285c70a8618342d980cb007d015e03980571816015c0398007003214fc3358083015203460c580ce81532a3489780191b9e000441386690eea0fd46738bfd0832171436b82db15163d9204fc7770cd614fc00d81b10bae17fa041d1910cd1015e039809f00ae02a40418896817b3a9c6f984c6810701cc04f80570152020a02bc10d00ae08d406840a9813e01cc05489cf13b2272c4e483f5017a37cc4ed40bd9392001c05e89af00c222ac54280d508060de205ec0190a7e174c2d1899507f22a2c23b86668153027c39d88ad162e2c840008ae1098a278204fc073000e0f8444b800707c201cc04f80a1820a033a04fc00707c2020e39d88ad00021da2039c00700321374680856b0ba6022403985af0106185c56e8a9d0226160a044c5d30345020e58a81651e0901ce2e98b990345018e003804580aa1372019c2f5008a1ddc79a81a1162a06dc1bd834280371adc0854007800e1e4c00d400780e617d427885f30222006400d8657000e17b403182910cfa0be424481df1a8618d404f8a94800f0064039801b0066360c02d8007052100ce00c8d0117fe0bd433380330e6a1c4465982d5052101ce04c801a800f1cd400382d51629016e428890b1a8500ce32b86e90105006e00c801b0066360c02d811109e217d431b851b0b7201cc2f680e91716171c001800b118a18343ad88870b8a01fe3cf868880e70a4428d85f5091e16742c282f9022216e43008637180a324c03985c70006002c3cc860d12ca101c76888c30a8a151c43d812280e7324c602821d0b7201fc4078a9b0142101c05e87c710ca01cc437407f8b722bec3a580738742022403f82ed0e6d016e0398033015229244ea80c311fa27fc02d89bc8153006430a801b006601cc2cd80a881a305cc0ac40a9939e033c4788a21144a27e44db83b500c222b445b8bdd15f61e542de85bb0bd217bc7d68c7112c2131a039c0331b06006c00c807301b229244ea89eb0e7622cc4558aab150a02a435b8ec51cfe034453440d9803600cc2cd80728123304c4c94073939e289439d88b311562c145428a21180a26dc06784130b5216947f88ec51cfe0cf408b8277132100ce00d803300e617b407481c680e7)))) (q (q (ReplayFast.packedGroup 6 0x5e3358c08800b0004003801719a600148a6401780020cb400b80770c15005e19f8000800f005c39d88ab150a021c0038cb319f61cd42bb80b681c301b405540df82322e141ba40bda26e000205dc00117fe195c066913880e7159c22c8cb70179005e05d801700e60366146800081a3179c18b40bb802e02ea063c0010eee0d9c0e981b905da0bcc1bd843f002206442eb811f205603748b140bd942616ac4d240bb80e6302a05ac00102361a5c26c8699015a01bc0b3827301760c9a056c11b026e442409d4067800a000200bc0ad016a02f400380170e6a1a8c3ba8dcf00ce3ae44618811162e25c42bb877a80cf1dd46738dce802f001c05a86cb000e019c05680bd01b602d429f86610e6a031c00b80cd99ea0002063c00100ce001c39a80ad017a036c05a853f0cc2005c625886b1a7219c403781ff02760b0200bc015000e1dd400b85fb035e25f439082db1852373a00bc5d712fa1c8416d8c29002d02f605a8067000e198405e80c70d9602be000853f11720dac0248aa10992140405740c7800202f405a8067000e10dc46586ca817b02d403380070d9602c6000853f0cc20dac024803b1dc215b424c80b101a6048205ac00700ce02b405a80ab800214fc330913700ae2d6c2b3817903f60e0405584750cb2389c2eb82a51e5d02d60038067015a01b2058c97d1e9e0042036c0010a7e19845ad80ab226e015c2eb806d02f2089c4be81dd05e20a8424240ad8002001c03380050d9602a6000825b011330b43be40738e6a001a033c099000d018e00080e116d9006e7bf8000800f000400d8073021e001c0a48b4f02aa2d9a00dc08900c628948ca807300c6280c4f783a501122894381801b0bce15cc2e98067104a106c2cf81991df22852031c4dd0036179c2b98063003601cc38180070d6e028e2e985730bce452465c8b0f0dae1b9408d86990d2e092c26c84df02da004479c826f044a01ba031c073000e185439d88b3155612d4031860d176637cc3a784a880c7437c4f88a051212018a00dc08911ee01cc044873b11562a1405189550b36006a051c001000e058435e409f8d321a5c0b78f850cd636f2044c001000e027c6808b5b01121b3204fc00116b61e840034093924a0002039c07309b901fe0008d010db5006e5128efd1a99003e000800f00de081c55c847d1cee41e2007c66b001e006a039c73b115615cc03f80930bce01ca049c001065a001c03b808d9a020224305407f813e001c00091371eba081c1ea858f132e16ac734406580022d6c02b853f02f22ad471f8be90dfe059a031c73b1a9222b445b806315f61e5475c8df31d4e13d4263406387ea236a030c52d000a302a003c00709b9015e05180008033000426c878503760c92003c06300ca015c381801914a228044f68901000d006603280570e06018c0308019120a0234501401980ca015c03085730e7622b445988ab163e2bec5558b43075a006403940618e0627bc47289e100c21cec1ae861b115a22cc46d8aab0f520fca032c573010e01942f3807e80af15cc04985e700ae27b403fc73b115601ce2008301150a02a202bc06300ae00045128cbf0b4600144d3406793de10041808a85222e3a44587807280af024c03180ad0bce1cec4568b1f1686075403f806700ad02b6031809e80cf019c00a409f800227943b485a3000a265a049c00100c60cb2003ca230e76352445688b711b616fc003408d944a0e9439d8d49115a22dc46d85bf15f61e541d68ce717fa2e7c28e841881171a8c00a8e230e4501fe39d88ad163e181457d80ef115622bc3a48ead075e051c22f801d0aae0402039c8e7049501b6000820103ee094a031c0630002159c5ad85d30b5e03546c440638ae60194031806d0e7622b458f8b4311562a144598aab00e629441a989be80e72bec1d680731492445c0598daf1d3e0c0474885c900e901ce57d83ad00320d4c4de406d80021cec4568b1f168622cc55589ef136227ac4f68dc71926301424f85bd17ba0e841dc89e11fda3312032c087018604cc39d88ad11562a143ae8e9f0b5202c2031c23500c601841d284130e061cec6a488ad116e236c58f8afb0f2a2d0c75c841908363a9c27a803703e5018e039806300022d6c2b44063800201dc1b2873b115a22cc5558063087201b426c806500d2022c88e4063963e2d0c7e880630ea501de5ad800080e727844f788e513d627b4302873b115a22cc58f8afb155603bc3a78c93093e052c2de8bdd022a0e8421b800106ca0c8421c84d90375019639b83be80c7000457d8b1f0bd6296452580ef003101864f788e5005e27b202dc30b0001014e2e880c0807f174c1df83d08057168c067401f8b2e02da000c0530001006657d8daf1d3e0fca009c9b3015a2812007c1b10eee14fc56c400795f61e5405e8eb88003001c00c802b007e04442f984f100021cd403080650a4a17b400984e6800300fc2788291003200ac003800f005600fc00f84e7022213c4000880f0e6a2eb4292401f807e156c01580190e6a018c046400f82220a440008827101e0eac31d86150e6a14942008bad19f62fac27380f5232217b48a4801f161e003c0ec403f803200ac003803f05c60194039804d12fa018432b807f002201dc1be809300b602d404f813d05ba174205ac5b10b5e04f464f409384523a3203fc6570a6e) (q (ReplayFast.packedGroup 6 0x21c443d861d08b21af401886c4810f0014219801b00be001c2dc80870eee02fc2e9817106fe1cfc0db85b10022039c26880d281873f4400a800507061cec45788ad0b8216fc58f8afb0f5a2d0c3a480c301de0a2c5288a531f7a06aa052c07d0009000604180010232043c7e8854f000e0d1c80d88af115a2c7c57d8b430e923f2c0688007068e3f441d3864881070014010c0f5025100060108fd1000215cc08c854f046a001c80d8347115a22bc58f8b431f962bec3a4815d163e187c0778ddf019e02946c981c9105d008603c80048003001402f801b01ea04040008021000a036409180f500be001c02a84d515d6309c2d780830bba0cda010c1230d760082080c0d9020103b61b0802e809b309c0414021800a0084003805f00360bd407a812302020004879846f09ae115c11984a1092e0cdc02680ed18f2096208cc015021f001400381090042025c10a80a1024601bc1cc8069038101e604b821501421744135405b80b609a2000c0790001042e5a78000820b18a400040ed81da0002080c127000103ee0c3800081eb072c00040f39d420002078cc23000103ae284800081c7074c00040398072000206fc6c100010376616800081b322ec00040d38ca60002067c05b06ed031642680008187016c14e40c18bd60002010c021000102fe0a080008167196400040af9e8a0002050ce6b0001027e626800081372d2400040838f6a0002035c3d7000101a6071800080cf2a0c00040638796000202fc3c30001014e1038000807707ec000403383ee000200dc3650001004e1b38000800f00040198005000e006c03380130cae33d401d8d3910d6037c0ff807720f60424160832306a900ee00086b7162a0f3409e80dd1d763922009c033002601dc6054013800a00cc003801b00ce00ec03b80130eba1b5c029805f1d1d014e126803e8027179c7b4873b11662aac2b9800507de333402990db1162004c637869503020492029c2151c9600fa01dc03301e9006e000836b0035008e0848022806700040038033007614fc45c80671ed219ac031873b116e1e5400280671ed2001c3ba83fb16ba1d742e286d715162c5439082db010610641d08d128077000429f866b0ba62a2c6258cf500dd00ce0038067000a000408c88b900461adc0358215002e027c06984471c45008e000866b189633d4735806f027a037475d8aea800f00cc03b80a1006601dc0338007004605cc03380f10e761d7c2e2875d0dae14fc4598aab151605a4000809500ce043c00280c9029e186c0358437042a046c07589cc8047008c019c077000e00ec01980671ed21cec4568afb000a01a40298bdc80d3019c7b4873b115a2bec58f85e7000a042400a874900d237a43b3855d196d021606c8c0a80bb0174502403b8066001c0338f6900ee00ec39a8661010a22bc047c6a301b60052042c07700ce1dd41fd853f0bce1cec45688ab116e2c7c57d87ad150a1e545ae875d0b8a1b5c2fd8a8b0332106c20f874505b61c8421b903100d201748c9403b9ed2001439d88ad163e2bec01d874b00a704541d0821500a500ee000803b1f9600547e8830d233500ce033800700ee1e4c019405d80b6181c3a3815d000a0e0c66b8cb71bbe03bc02e809b053a21243fc83fb16ba2d9c27480850dc235da019cf690e7622b458f8b43116e1e544558a8511662aac58083fb16ba236c5878033018a166c75a8a471e1e2924760817f093d00ce39d88ad163e2d0c4598aab15f626dc5118a21144a0d7405988d3048d001e0008005000e008c5ad8109019e04c40828067005205cc6f980c8804700040618b5b0045001e079800700022d6c047803280d333a45118319062d00ce0008005021200545ad80671fa2302c2e980af197e1d9c39d86d9006622b201dc21500d2030426c82ce800f00140798007002a00040148fd10cf2012429f84c908b200ec2438b5b00ce03ec4a49031232e1b640c64007800219e41b580491542232c0378029007e085400380be81eb01dc47b406b8002085403540f38002019c5ad8235018a03ca035c27d1b2e39ac35d806a818b2c042cd8793018a23f4523802f149103ce000806716b608d44fc88f1144628841a4802f144a1cd45b08a1c817322cc55589b5142a304c50b409380fa1372033c0b900ce013c000800520ca0f0c47b8c0b03721ddc049848101fa08c205cc001000a41941b383c301720b1c47b40b189c60002057c101129101864db83631339001e2ea84d10b6d0016003800501e900a60008663119602c421b80ae800b000408f8007000a03cc669400580020184003833b0cc60bd40028777025e0f6402680290e4a25f408581b11c2904be000877705ea198c60a82c71e8a14f427f897d032a40aa094c0010c52048e21c800082431bbc2988720823f1cd40304113812a0d8c07b4061800e018407ac0f50226252400341138366000207ac00701ea0d1c03b8101868e3da407d8349113903ee000803b0cf203ea07ac0f5018a001a07ac0010366001a078c10f06be0252044ce23086e1c8a030c001011203c4002800700c2334a063c00105da02740638e0920550226078800501ea04040448668821b0d3c4d3410b80023d140f781411ff60b5c25e410181ea03c447f40898112000207ac00101e203ce030800481e3015400240b7964e0002043c34f1345) (ReplayFast.packedGroup 6 0x143bb8003013608ac2ea837b0b5e1094268864480230b8c002805f002a0c1414f833700220e5c136810500dd003e03b800b0c1100260008007002e01dc27384b10a9e0a4400485e7001e17b41d2800b0a4a0d5c4078afb10323ae40238b07188e1abc0a98184801f002403b80030152002c3664009800217d4148800900171cd4001c4dd00020064001800b0056071a005c001000617b4148801d000e000400185ed05220fd41d280190d6e042c30080350d360aa43ae40038002007c00c80eb0c0218dc007805f00fa171c001800b0c1a009c2fa85d30081009e00080070a3625943ae88c507de221c0168396801f000414881f900020a4454080190d6e007c36b869709be136401385d300e2003c05685b0804f1af400980b6803f000402a80770bea139c000801901d6180431b801f0126171c001800b004d00b612e868a804f31c42e28040803f001c000801901d618041a58637043a104c1488035080233743ae880f1026002c37186e515f6206458286b71b923a7c59a82770572156a00dc007002e16fc2e080368033000400c85ed0036007c0e38001021203a200fc0010036006400f802700ee1822013c0010032006c33e807900021e6200fc67d000218dc0848796803700040188027005e012c300801b003217b4148801d096200b428d801f079214fc5f480bd086e38fc38b8064805f0004013801b0bce0a4400c8107005d00b60038017000214942a186370c0a0f3c2f68dc50522007433f80330dfa339c58386e30b9e230c46288bd01ca1a345c388490612078c01684cf08be113a019c001000e005c31b8605079e14946e2835d0b8200dc67385cf0b9a0472017c007000217b431b86011b8a0fd41d281ad0d362d9c40788110dc62064414836d188d009e0008291003217b431b84b10c0a00bc28d802709ce00c45bd85248063006400d8001000e174c2f68291003a0fd431b85b10256379c35180a2804f00040038017005e146c00c85ed05220fd41d286370962181401885250a8600d407c870f0d1a22f42e785cd10363ae476383872292009c15e811c80630004017801b003217b4148801d0ba600c400080070ba60a442f683c902e216c456e84e10256160c01e8de701fa00cc3518e23016900c629f8679009213241f385ae805f006c03b809709b9007e04b86cc8037000400c85ed0522007431b801b01d10076000800b17f9006e00085f5096201dc0008007002e139c2f6829107ea00d41a38eb31b66321441484f50d6216f4408803704421e3200cc0450002001c2fa80190036146c2dc800100be007410a807d00ce00fc292401d8002001c31b85c70006002c08a8df3118a0fbc443839704ba06aa00dc001003217d420986370036180400f85c7182621ec00e401f80f2137200ec001002e001c25888c3025a221431b86050b8e000c0058115020616f402d401b8042006600085f50c6e0a4401a80190a360074256801a803b00043c4851a8037001c0008017096218141e78ec508023a7c602875f022e039441d801b118621ec42781fd10662cb200dc001000e005c2588dad075a007200cc001006a0a442fa86370032180400d807709cd006e0008007002e12c476284010a421d7440786e3163e2bec6e3812d1b5e3a7c03a401980020a4420086370f2e006c09186bb0031005e00085f2800f00040884005836e0142000c0170002001c1a38005000e027c66940178002005c00386c2802f001c00b9095002e007c000802f0e7600c42d180071746269a018c8b3155622b450188e9140a407c3068bb30e9e1024153402f800a00ae35b90f304d5005e00f80172336000403f8017003e466c00080070119005e00f80070002042c35b8005070208bc062802b0d8a19ac625801701be0284078806e80571adc2b580690162014c7ae401f8e760004002809f005600c42d1801e80571cec0008005013e00bc02b801f0b56340405c401f91662aac00389a7012226a2000c007000203dc00f802a807f0fbc595401f807e000400380f70e6a007a01fc001007e055403d8001007e055406480a7000e020c04a8113220100fe002805900c500562e8809d0b61000600380010d9600fc02680010e6a0214055800100c2005401f8007009a0fdc39d88ad15f61d241c0873500ba19dc0608072809b000401f8007009a01b439a86cc80e7292c5b08a3480bb00fc003901b11562a1445687ad15f62c7c1a38061002a0174500406180c200fc031c005021e021a030c0070d96000201fc00700021b2c017804d000202a401f8015000e334c39d88ad163e01cc1c5404d8132000201fc00500be001c331812305ea037409080fb066e1ddc02683988003000401f4057800e01840658a24807f001c35e86c501aa19a2000c03f1fa20054000800700ae0fdc03183a705d2025e06a830e80af001401f8fd1002a00040038cd300c601543bb80bd0d9a352c0bc8057013a09c420580f280c7001c1d38752807f001c04b8669000a0854052803f00c61c52052c0070d7a025e00280010062021e04b821501420e7456880b28063029426e402f80b20012000c031000208d40038347203622b458f8b43010e001c7d785a3134a00bc4d34087800e26744fc8a2301da2892018c001000e19a42098005000210cc05280c31fa2005400080072022043404387471186))) (q (ReplayFast.packedGroup 3 0x3b4437086df0b9e003200ac001000e1c242e384b1002a394408a40158002146c30e8001000e19f429285ed10ea1e541988b0f187e3ad4370801b0239004e0008003005214fc2f6810901b60a4421b8c8f19cd004600280030d96001c000800f0a4a00243bb80050006004c0979191009e031c071805f00d602bc01a853d2056175c04580890e120d12007c0250013000c3c98005800602ec002800f00ee000c04b80e10d9900160038001001e000c054855b00121ddc03b84e70962020419980210e120b8c300897d000a0d2c0218011002a077c568803b01fe03cc03782db066e14f427f84d10baa192c293401585c6) (q (ReplayFast.packedGroup 2 0x1c0018657019a312c03780090a7e00342f6802315160924148400d8002003c2928007000a146c00186cb0b0e00e42ad4007800a000c3658001000a146c005852501ae001c00080050016002400880030052180404781ad0026000400380170e12171c33e851b0a4a150c2f684b1002a117c2ae875d16ba) (ReplayFast.packedGroup 0 0x1000a146c005852501ae001c00186c30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458667 : (runProg 6 (evenMask 217) (s2458667,get4 s2458667 0) p2458667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458667 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,Z4095,Z882,Z882⟩,(R u63 (R u27 Z1547 27) 63),(R Z2486 u108 108)⟩,⟨⟨(R u71 Z301 71),Z3801,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1053 u69 69),Z1743,Z2701⟩,⟨⟨(R Z521 u91 91),Z3925,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1950 70),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z706 7),Z4002,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u91 91),Z2214,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3602,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z916 27),Z4115,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1613 u64 64),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3835,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),Z1783,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z575 u108 108),Z3946,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2002 71),(R u120 Z2908 120)⟩,⟨⟨Z755,(R Z4023 u45 45),Z755,Z755⟩,Z1481,(R u44 Z2238 44),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,(R Z4135 u45 45),Z978,Z978⟩,Z1637,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z421,Z3875,Z421,Z421⟩,(R u7 Z1129 7),(R Z1847 u108 108),Z2786⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,(R u27 Z1378 27),Z2059,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z790,Z4042,Z790,Z790⟩,Z1505,Z2348,Z3417⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3754,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1017,Z4160,Z1017,Z1017⟩,Z1705,(R u120 Z2679 120)⟩,⟨⟨Z463,Z3907,Z463,Z463⟩,(R Z1186 u56 56),Z1895,(R u63 Z2821 63)⟩,⟨⟨(R u70 Z664 70),Z3984,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,(R u44 Z2132 44),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z847,Z4077,Z847,Z847⟩,Z1526,(R Z2432 u127 127),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4100,Z892,Z892⟩,(R u63 (R u27 Z1553 27) 63),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z309 71),Z3809,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),Z1749,(R Z2721 u61 61)⟩,⟨⟨Z528,Z3929,Z528,Z528⟩,(R u57 Z1235 57),(R u7 Z1968 7),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R u44 Z2226 44),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3616,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z4120,Z931,Z931⟩,Z1621,Z2580⟩,⟨⟨(R u1 Z370 1),Z3854,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),Z1797,Z2760⟩,⟨⟨(R Z579 u108 108),Z3952,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1321 u122 122),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z768,Z4027,Z768,Z768⟩,Z1487,(R u44 Z2242 44),Z3380⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,⟨Z990,Z4141,Z990,Z990⟩,(R u1 Z1647 1),(R u123 Z2625 123)⟩,⟨⟨Z433,Z3879,Z433,Z433⟩,(R u71 Z1144 71),(R Z1851 u108 108),(R u120 Z2791 120)⟩,⟨⟨(R Z628 u69 69),Z3968,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1382 27),(R u57 Z2078 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4049,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1511,(R u63 Z2390 63),Z3441⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3762,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1027 u5 5),Z1720,(R u120 Z2684 120)⟩,⟨⟨Z472,Z3913,Z472,Z472⟩,Z1194,(R u6 Z1912 6),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z676 70),Z3990,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R (R (R Z2165 u105 105) u108 108) u110 110),Z3303⟩,⟨⟨Z858,(R Z4081 u45 45),Z858,Z858⟩,Z1531,(R u44 Z2436 44),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z4105,Z897,Z897⟩,(R (R Z1586 u91 91) u127 127),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z313 71),Z3817,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),Z1763,(R Z2726 u61 61)⟩,⟨⟨(R u44 Z540 44),Z3935,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1286,(R u7 Z1978 7),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z729 71),Z4012,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u44 Z2230 44),Z3333⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R Z949 u91 91),Z4125,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1627,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3861,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,(R Z1822 u52 52),Z2771⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3956,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R u27 Z1344 27) u59 59),(R u120 Z2040 120),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z775,Z4034,Z775,Z775⟩,Z1492,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3386⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3699,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4147,Z998,Z998⟩,(R u65 Z1670 65),Z2639⟩,⟨⟨Z448,Z3898,Z448,Z448⟩,(R u71 Z1152 71),Z1880,Z2796⟩,⟨⟨(R u6 Z641 6),Z3974,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,(R u44 Z2118 44),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z809 1),Z4053,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,(R Z2404 u45 45),Z3469⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3778,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1035,Z1725,Z2688⟩,⟨⟨(R u27 Z484 27),Z3917,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u120 Z1202 120),(R u6 Z1923 6),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z691 7),Z3994,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R (R (R Z2169 u108 108) u110 110) u122 122),(R u120 Z3307 120)⟩,⟨⟨Z868,Z4085,Z868,Z868⟩,(R u27 Z1535 27),(R Z2459 u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z903 27),Z4110,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1609 u64 64),Z2551⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3824,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),Z1775,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z564,Z3942,Z564,Z564⟩,(R Z1294 u58 58),(R u71 Z1994 71),(R u120 Z2904 120)⟩,⟨⟨Z739,Z4019,Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2234 44),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u52 52),Z4130,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1633,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),Z1835,(R u120 Z2781 120)⟩,⟨⟨Z612,Z3960,Z612,Z612⟩,(R (R u27 Z1348 27) u59 59),Z2048,Z3052⟩,⟨⟨Z784,Z4038,Z784,Z784⟩,Z1497,Z2341,Z3410⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3708,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4153,Z1002,Z1002⟩,Z1693,Z2675⟩,⟨⟨Z454,Z3903,Z454,Z454⟩,Z1158,Z1886,(R u63 Z2817 63)⟩,⟨⟨(R u6 Z650 6),Z3980,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2124,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z824 65),Z4057,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,Z2413,Z3488⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3786,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1043,Z1733,(R u120 Z2692 120)⟩,⟨⟨Z501,(R Z3921 u45 45),Z501,Z501⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1938 70),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z700 7),(R Z3998 u45 45),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1422 u91 91),Z2181,(R Z3313 u127 127)⟩,⟨⟨Z875,Z4091,Z875,Z875⟩,(R u27 Z1540 27),(R (R Z2482 u108 108) u110 110),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4096,Z884,Z884⟩,(R u63 Z1549 63),(R (R Z2487 u108 108) u110 110)⟩,⟨⟨(R u71 Z302 71),Z3803,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1055 u69 69),Z1744,Z2704⟩,⟨⟨(R Z524 u91 91),Z3926,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R Z1952 u110 110),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z714 71),Z4003,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R (R Z2218 u105 105) u108 108),Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z4116,Z921,Z921⟩,Z1616,(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3837,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),Z1794,Z2753⟩,⟨⟨(R Z576 u108 108),Z3947,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2003 71),(R u120 Z2909 120)⟩,⟨⟨Z758,Z4024,Z758,Z758⟩,Z1482,(R u44 Z2239 44),Z3375⟩⟩,⟨⟨⟨Z161,Z3663,Z161,Z161⟩,⟨Z979,(R Z4137 u45 45),Z979,Z979⟩,Z1638,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z424,Z3876,Z424,Z424⟩,(R u7 Z1130 7),Z1848,Z2787⟩,⟨⟨Z622,Z3965,Z622,Z622⟩,(R u27 Z1379 27),(R u57 Z2067 57),Z3158⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1508,(R Z2351 u45 45),Z3424⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3756,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4165,Z1019,Z1019⟩,Z1707,(R u120 Z2680 120)⟩,⟨⟨Z466,Z3908,Z466,Z466⟩,(R Z1187 u56 56),(R Z1900 u69 69),(R u63 Z2823 63)⟩,⟨⟨(R u70 Z667 70),Z3987,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,Z2135,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z849,Z4078,Z849,Z849⟩,Z1528,(R Z2433 u127 127),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4102,Z894,Z894⟩,Z1562,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z310 71),Z3810,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1065 6),Z1752,(R Z2722 u61 61)⟩,⟨⟨(R u44 Z531 44),Z3930,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1269,(R u7 Z1973 7),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z723 71),Z4009,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),(R u44 Z2227 44),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3619,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z4121,Z937,Z937⟩,Z1622,Z2583⟩,⟨⟨(R u1 Z373 1),Z3858,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),Z1798,Z2761⟩,⟨⟨Z580,Z3953,Z580,Z580⟩,(R u27 Z1327 27),(R Z2034 u56 56),(R u57 Z2927 57)⟩,⟨⟨Z769,Z4029,Z769,Z769⟩,Z1488,(R u44 Z2243 44),Z3382⟩⟩,⟨⟨⟨Z188,Z3689,Z188,Z188⟩,⟨Z992,Z4142,Z992,Z992⟩,(R u1 Z1649 1),(R u123 Z2628 123)⟩,⟨⟨Z437,Z3881,Z437,Z437⟩,(R u71 Z1146 71),Z1852,(R u120 Z2792 120)⟩,⟨⟨Z633,Z3969,Z633,Z633⟩,(R u27 Z1383 27),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4050,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,(R u63 Z2392 63),Z3443⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3763,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1028 u5 5),Z1721,(R u120 Z2685 120)⟩,⟨⟨Z474,Z3914,Z474,Z474⟩,(R u120 Z1196 120),(R u6 Z1914 6),(R u120 Z2835 120)⟩,⟨⟨(R Z682 u110 110),Z3991,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1415,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R u120 Z3304 120)⟩,⟨⟨Z860,Z4082,Z860,Z860⟩,Z1532,Z2439,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4106,Z898,Z898⟩,Z1587,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3818,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),Z1768,Z2736⟩,⟨⟨Z554,Z3936,Z554,Z554⟩,(R Z1291 u58 58),(R u71 Z1988 71),(R u120 Z2901 120)⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R u44 Z2231 44),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z950 u91 91),Z4126,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1628,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z383 1),Z3862,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),Z1826,(R Z2776 u56 56)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3957,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R u27 Z1345 27) u59 59),Z2042,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1493,(R (R Z2326 u110 110) u125 125),Z3388⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3701,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z4148,Z999,Z999⟩,(R u65 Z1673 65),(R u123 Z2640 123)⟩,⟨⟨Z450,Z3900,Z450,Z450⟩,(R u71 Z1153 71),Z1881,Z2797⟩,⟨⟨(R u6 Z642 6),Z3975,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,(R u44 Z2119 44),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u1 Z811 1),(R Z4054 u45 45),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2409,Z3470⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3780,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,Z1727,Z2689⟩,⟨⟨(R u27 Z490 27),Z3918,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u120 Z1204 120),(R u6 Z1924 6),Z2844⟩,⟨⟨(R u7 Z694 7),Z3995,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,Z2170,(R u120 Z3308 120)⟩,⟨⟨Z870,Z4087,Z870,Z870⟩,Z1537,Z2469,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z4111,Z905,Z905⟩,(R Z1610 u64 64),Z2560⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3825,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),Z1777,(R Z2749 u113 113)⟩,⟨⟨Z567,Z3943,Z567,Z567⟩,(R Z1295 u58 58),(R u71 Z1997 71),(R u120 Z2905 120)⟩,⟨⟨Z745,Z4020,Z745,Z745⟩,(R Z1478 u125 125),(R u44 Z2235 44),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u52 52),(R Z4132 u45 45),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1634,Z2594⟩,⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1837,(R u120 Z2782 120)⟩,⟨⟨Z613,(R Z3961 u45 45),Z613,Z613⟩,Z1375,(R u120 Z2049 120),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z786,(R Z4039 u45 45),Z786,Z786⟩,Z1499,Z2343,Z3412⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3746,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4155,Z1003,Z1003⟩,Z1696,Z2676⟩,⟨⟨Z457,Z3904,Z457,Z457⟩,Z1163,Z1889,Z2818⟩,⟨⟨(R u6 Z651 6),Z3981,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,Z2126,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z830 65),Z4058,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2415,Z3489⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3787,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1045,Z1736,Z2693⟩,⟨⟨Z504,(R Z3922 u45 45),Z504,Z504⟩,(R u57 Z1223 57),(R u70 Z1941 70),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z701 7),Z3999,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1423 u91 91),Z2183,Z3317⟩,⟨⟨Z876,Z4092,Z876,Z876⟩,(R u63 (R u27 Z1541 27) 63),(R (R Z2483 u108 108) u110 110),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z4097,Z886,Z886⟩,(R u63 Z1550 63),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z303 71),Z3805,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1057,Z1745,Z2707⟩,⟨⟨(R Z526 u91 91),Z3927,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),Z1958,(R u120 Z2893 120)⟩,⟨⟨(R u71 Z717 71),Z4004,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R u44 Z2224 44),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z4117,Z925,Z925⟩,Z1619,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3839,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),Z1795,Z2758⟩,⟨⟨(R Z577 u108 108),Z3948,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2004 71),(R u120 Z2910 120)⟩,⟨⟨Z760,Z4025,Z760,Z760⟩,Z1485,(R u44 Z2240 44),Z3376⟩⟩,⟨⟨⟨Z162,Z3666,Z162,Z162⟩,⟨Z981,(R Z4138 u45 45),Z981,Z981⟩,Z1639,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z427,Z3877,Z427,Z427⟩,(R u71 Z1139 71),(R Z1849 u108 108),Z2788⟩,⟨⟨Z625,Z3966,Z625,Z625⟩,(R u27 Z1380 27),(R u57 Z2072 57),Z3178⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,Z2382,Z3425⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3757,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1022,Z1710,Z2681⟩,⟨⟨Z468,Z3911,Z468,Z468⟩,Z1191,(R Z1901 u69 69),(R u63 Z2824 63)⟩,⟨⟨(R u70 Z670 70),Z3988,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R Z2142 u58 58),(R u120 Z3301 120)⟩,⟨⟨Z854,Z4079,Z854,Z854⟩,Z1529,(R Z2434 u127 127),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z4103,Z895,Z895⟩,Z1563,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z311 71),Z3811,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),Z1754,(R Z2724 u61 61)⟩,⟨⟨(R u44 Z536 44),Z3933,(R u44 Z536 44),(R u44 Z536 44)⟩,Z1274,(R u7 Z1976 7),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z726 71),Z4010,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R u44 Z2228 44),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3620,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z945 u91 91),(R Z4123 u45 45),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1623,Z2586⟩,⟨⟨(R u1 Z376 1),Z3859,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),Z1799,Z2762⟩,⟨⟨Z583,Z3954,Z583,Z583⟩,(R u27 Z1333 27),(R Z2035 u56 56),(R u57 Z2928 57)⟩,⟨⟨Z771,Z4030,Z771,Z771⟩,Z1490,Z2317,Z3384⟩⟩,⟨⟨⟨Z189,Z3690,Z189,Z189⟩,⟨Z994,Z4144,Z994,Z994⟩,(R u1 Z1655 1),(R u123 Z2629 123)⟩,⟨⟨Z440,Z3896,Z440,Z440⟩,(R u71 Z1148 71),(R (R Z1874 u5 5) u45 45),(R u120 Z2793 120)⟩,⟨⟨(R u6 Z635 6),Z3970,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1384 27),(R Z2086 u45 45),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4051,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,(R u63 Z2399 63),Z3445⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3775,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,Z1722,(R u120 Z2686 120)⟩,⟨⟨(R u27 Z477 27),Z3915,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u120 Z1198 120),(R u6 Z1915 6),(R u120 Z2836 120)⟩,⟨⟨Z686,Z3992,Z686,Z686⟩,Z1416,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z3305 120)⟩,⟨⟨Z863,Z4083,Z863,Z863⟩,Z1533,(R u44 Z2442 44),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z4107,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1589,Z2541⟩,⟨⟨Z315,Z3820,Z315,Z315⟩,(R u6 Z1074 6),Z1773,Z2742⟩,⟨⟨Z555,Z3940,Z555,Z555⟩,(R Z1292 u58 58),(R u71 Z1991 71),(R u120 Z2902 120)⟩,⟨⟨(R u71 Z732 71),Z4016,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R u44 Z2232 44),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4127,Z951,Z951⟩,Z1629,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z386 1),Z3863,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),Z1828,(R Z2777 u56 56)⟩,⟨⟨Z609,Z3958,Z609,Z609⟩,(R (R u27 Z1346 27) u59 59),(R u120 Z2043 120),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z778,Z4036,Z778,Z778⟩,Z1494,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3390⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3703,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z4150,Z1000,Z1000⟩,(R u65 Z1679 65),(R Z2643 u113 113)⟩,⟨⟨Z451,Z3901,Z451,Z451⟩,(R u71 Z1155 71),Z1883,Z2804⟩,⟨⟨(R u6 Z644 6),Z3976,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,(R u44 Z2121 44),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z814,Z4055,Z814,Z814⟩,Z1518,Z2410,Z3472⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3783,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1039,Z1730,(R u120 Z2690 120)⟩,⟨⟨(R u27 Z493 27),Z3919,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u120 Z1207 120),(R u6 Z1925 6),Z2845⟩,⟨⟨(R u7 Z695 7),Z3996,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R u44 Z2171 44),Z3309⟩,⟨⟨Z872,Z4088,Z872,Z872⟩,(R u63 Z1538 63),Z2470,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z907 27),Z4113,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1611 u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3830,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),Z1778,(R Z2750 u125 125)⟩,⟨⟨Z570,Z3944,Z570,Z570⟩,Z1307,(R u71 Z1999 71),(R u120 Z2906 120)⟩,⟨⟨Z749,Z4021,Z749,Z749⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2236 44),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u52 52),(R Z4133 u45 45),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1635,Z2607⟩,⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),Z1841,(R u120 Z2783 120)⟩,⟨⟨Z616,(R Z3962 u45 45),Z616,Z616⟩,(R u27 Z1376 27),(R u120 Z2051 120),(R u123 Z3083 123)⟩,⟨⟨Z787,Z4040,Z787,Z787⟩,Z1500,Z2345,Z3413⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3749,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4156,Z1004,Z1004⟩,Z1699,Z2677⟩,⟨⟨Z459,Z3905,Z459,Z459⟩,Z1168,Z1890,Z2819⟩,⟨⟨(R u6 Z653 6),Z3982,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,(R u44 Z2128 44),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4060,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,Z2419,Z3491⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3789,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1048,Z1741,Z2697⟩,⟨⟨Z507,Z3923,Z507,Z507⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z703 7),Z4000,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1424 u91 91),Z2188,Z3318⟩,⟨⟨Z878,(R Z4093 u45 45),Z878,Z878⟩,(R u63 Z1543 63),(R (R Z2484 u108 108) u110 110),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z4099,Z889,Z889⟩,(R u63 (R u27 Z1552 27) 63),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z308 71),Z3806,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1060 6),Z1746,Z2713⟩,⟨⟨Z527,Z3928,Z527,Z527⟩,(R u57 Z1234 57),(R u7 Z1967 7),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z720 71),Z4005,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R u44 Z2225 44),Z3324⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3615,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4118,Z928,Z928⟩,Z1620,Z2579⟩,⟨⟨Z368,Z3841,Z368,Z368⟩,(R u70 Z1099 70),Z1796,Z2759⟩,⟨⟨(R Z578 u108 108),Z3951,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1320 u89 89) u122 122),Z2005,(R u120 Z2911 120)⟩,⟨⟨Z761,Z4026,Z761,Z761⟩,Z1486,(R u44 Z2241 44),Z3378⟩⟩,⟨⟨⟨Z163,Z3668,Z163,Z163⟩,⟨Z988,Z4140,Z988,Z988⟩,(R u1 Z1644 1),(R Z2620 u59 59)⟩,⟨⟨Z431,Z3878,Z431,Z431⟩,(R u71 Z1142 71),(R Z1850 u108 108),(R u120 Z2790 120)⟩,⟨⟨(R Z627 u69 69),Z3967,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1381 27),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,(R u63 Z2388 63),Z3427⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3759,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),Z1715,Z2683⟩,⟨⟨Z469,Z3912,Z469,Z469⟩,(R u120 Z1193 120),Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u70 Z673 70),Z3989,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3302⟩,⟨⟨Z856,Z4080,Z856,Z856⟩,Z1530,Z2435,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,(R Z4104 u45 45),Z896,Z896⟩,(R (R Z1585 u91 91) u127 127),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z312 71),Z3816,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),Z1760,(R Z2725 u61 61)⟩,⟨⟨Z538,Z3934,Z538,Z538⟩,Z1280,(R u7 Z1977 7),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z727 71),Z4011,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),(R u44 Z2229 44),Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3627,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z948 u91 91),Z4124,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1626,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3860,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,Z1803,Z2770⟩,⟨⟨(R Z601 u5 5),Z3955,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),Z2038,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z772,Z4032,Z772,Z772⟩,Z1491,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3385⟩⟩,⟨⟨⟨Z190,Z3697,Z190,Z190⟩,⟨Z995,Z4145,Z995,Z995⟩,Z1661,Z2630⟩,⟨⟨Z443,Z3897,Z443,Z443⟩,(R u71 Z1150 71),(R (R Z1876 u5 5) u45 45),(R u120 Z2794 120)⟩,⟨⟨(R u6 Z638 6),Z3973,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1385 27),Z2117,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4052,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R u63 Z2401 63),Z3446⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3776,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1034,Z1724,Z2687⟩,⟨⟨(R u27 Z480 27),Z3916,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1200,(R u6 Z1921 6),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z688 7),Z3993,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3306⟩,⟨⟨Z866,Z4084,Z866,Z866⟩,Z1534,(R u44 Z2448 44),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z4108,Z902,Z902⟩,Z1601,Z2548⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),Z1774,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z558,Z3941,Z558,Z558⟩,(R Z1293 u58 58),(R u71 Z1993 71),(R u120 Z2903 120)⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2233 44),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4129,Z952,Z952⟩,Z1631,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z391,Z3864,Z391,Z391⟩,(R u7 Z1120 7),Z1829,(R u120 Z2780 120)⟩,⟨⟨Z610,Z3959,Z610,Z610⟩,(R (R u27 Z1347 27) u59 59),(R u120 Z2045 120),(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩,⟨⟨Z781,Z4037,Z781,Z781⟩,Z1496,(R (R Z2328 u105 105) u125 125),Z3403⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3706,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4151,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),(R u120 Z2674 120)⟩,⟨⟨Z453,Z3902,Z453,Z453⟩,(R u71 Z1156 71),Z1884,Z2806⟩,⟨⟨(R u6 Z648 6),Z3979,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,Z2122,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u65 Z821 65),Z4056,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,Z2412,Z3477⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3784,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1041,Z1731,(R u120 Z2691 120)⟩,⟨⟨Z496,Z3920,Z496,Z496⟩,Z1210,(R u70 Z1935 70),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z697 7),(R Z3997 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R u44 Z2177 44),(R u120 Z3310 120)⟩,⟨⟨Z873,Z4090,Z873,Z873⟩,(R u27 Z1539 27),Z2471,Z3522⟩⟩⟩,⟨⟨⟨⟨Z35,Z3598,Z35,Z35⟩,⟨(R u27 Z913 27),(R Z4114 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1612 u64 64),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3833,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),Z1780,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z574,Z3945,Z574,Z574⟩,Z1312,(R u71 Z2000 71),(R u120 Z2907 120)⟩,⟨⟨Z751,Z4022,Z751,Z751⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2237 44),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u52 52),(R Z4134 u45 45),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1636,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3874,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R Z1846 u108 108),Z2784⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,(R u27 Z1377 27),(R u120 Z2054 120),(R u123 Z3087 123)⟩,⟨⟨Z789,Z4041,Z789,Z789⟩,Z1502,Z2346,Z3415⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3752,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z4159,Z1013,Z1013⟩,Z1701,(R u120 Z2678 120)⟩,⟨⟨Z460,Z3906,Z460,Z460⟩,Z1174,Z1892,(R u63 Z2820 63)⟩,⟨⟨(R u70 Z661 70),Z3983,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R u44 Z2130 44),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z845,Z4061,Z845,Z845⟩,Z1525,Z2421,Z3495⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3792,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1051 u69 69),Z1742,Z2700⟩,⟨⟨Z513,Z3924,Z513,Z513⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z704 7),Z4001,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1425 u91 91),(R u123 Z2213 123),Z3319⟩,⟨⟨Z880,Z4094,Z880,Z880⟩,(R u63 Z1544 63),(R Z2485 u110 110),Z3548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458667 ok2458667)
