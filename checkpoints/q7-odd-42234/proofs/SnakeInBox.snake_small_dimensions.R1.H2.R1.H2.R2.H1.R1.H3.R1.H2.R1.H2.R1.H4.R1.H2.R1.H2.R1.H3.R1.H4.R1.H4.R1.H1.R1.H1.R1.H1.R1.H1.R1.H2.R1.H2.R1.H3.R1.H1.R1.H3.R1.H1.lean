import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2312686 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 56630687883331) (lf 6913040483)) (node (node (lf 100615582834835) (lf 1523770) (lf 100615582834835) (lf 100615582834835)) (lf 11216124835161333661736) (lf 5436448837) (lf 59930565173323)) (node (node (lf 14832345237) (lf 138553498501216) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 5839151171) (lf 7449927759)) (node (lf 1315106069726666786) (lf 35738356260897) (lf 68725987057741) (lf 8389361724))) (node (node (node (lf 13423149193) (lf 3342661) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 1035941177416278210) (lf 15906709733)) (node (node (lf 252219172996694036) (lf 123157516910646) (lf 252219172996694036) (lf 252219172996694036)) (lf 3691405331) (lf 1695823) (lf 62129722712109)) (node (lf 14966595743) (lf 855787295844155546) (lf 51682885648406) (lf 62129856946257)) (node (lf 56628003266595) (lf 106115557171361) (lf 6510338139) (lf 141304224555201))) (node (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 128106595131529) (lf 131407277777063)) (node (node (lf 50031738740763) (lf 138550948364346) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091735) (lf 16040714443) (lf 139104396091627)) (node (lf 10625612834976808796184) (lf 106115557187741) (lf 136903762043033) (lf 132507057856721)) (node (lf 819750800968704162) (lf 5033746499) (lf 123710025162911) (lf 3178761))) (node (node (node (lf 1243008891927830546) (lf 126454038577176) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16040452267) (lf 120410416455883) (lf 132506789388489)) (node (node (lf 4093878299) (lf 136352864600136) (lf 4093878299) (lf 4093878299)) (lf 66524816023577) (lf 114912858317001) (lf 9298240007368015970476)) (node (lf 2617548835) (lf 4228341815) (lf 122060556427466) (lf 2072825)) (node (lf 128104447402149) (lf 6778626117) (lf 123710025212113) (lf 3195157)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 12027736550504854511682) (lf 7181492323)) (node (node (lf 118209782161559) (lf 1785946) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 7315497029) (lf 495455339819909162)) (node (node (lf 2214846487) (lf 138553766936676) (lf 2214846487) (lf 2214846487)) (lf 34638576115755) (lf 6241804357) (lf 132507192090831)) (node (lf 125905692598437) (lf 292768064666533936) (lf 105181121531399715726917660) (lf 16980484317))) (node (node (node (lf 147339658756124) (lf 3342663) (lf 147339658756124) (lf 147339658756124)) (lf 7315365933) (lf 43985364631620) (lf 15906676901)) (node (node (lf 101715631349911) (lf 131953610063926) (lf 101715631349911) (lf 101715631349911)) (lf 1499191) (lf 7449747535) (lf 68726792478797)) (node (lf 12819095703) (lf 35738222026797) (lf 119311441649815) (lf 62129789829168)) (node (lf 10847144907794660253730) (lf 141300197728417) (lf 6510338127) (lf 141303419248833))) (node (node (node (lf 5570207763) (lf 3211631) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 120407194837147) (lf 125357211287616) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168982) (lf 8781650092566125297862) (lf 130307900350669)) (node (lf 106113677910169) (lf 139101174472877) (lf 1117015867454570696) (lf 141303419314353)) (node (lf 1384489) (lf 13356277955) (lf 1008928926708973726) (lf 3195149))) (node (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 6241394717) (lf 125358687682646) (lf 6241394717) (lf 6241394717)) (lf 136902151184567) (lf 123709085556937) (lf 62129856929895)) (node (lf 3422871587) (lf 4228309023) (lf 122060489179290) (lf 17249018089)) (node (lf 101716705222793) (lf 125907840344261) (lf 141302345490641) (lf 3277079)))) (node (node (node (node (lf 1122313) (lf 3178813) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 118211393167559) (lf 7181459491)) (node (node (lf 118209782210711) (lf 1917034) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833321) (lf 14832738507) (lf 131407411765419)) (node (node (lf 4228112411) (lf 138553901154406) (lf 4228112411) (lf 4228112411)) (lf 279256166205571098) (lf 5503483924) (lf 131407411994831)) (node (lf 125355869667493) (lf 292766964886405152) (lf 139103053766861) (lf 7449862207))) (node (node (node (lf 13691617436) (lf 3342667) (lf 13691617436) (lf 13691617436)) (lf 15906218155) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 6789122479188201341064) (lf 109963645616186) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680295) (lf 7449731143) (lf 62129722662957)) (node (lf 1318945) (lf 68723570860061) (lf 118761685827734) (lf 132507192107217)) (node (lf 127004935774371) (lf 9445602264933595545776) (lf 6376087583) (lf 1157563658807279808))) (node (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 1663051) (lf 132506789404901)) (node (node (lf 102815008776339) (lf 136352327729216) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 62128917192783) (lf 139104396091621)) (node (lf 123705863938201) (lf 1135012671898615964) (lf 423388948615282762) (lf 8892402629997261095088)) (node (lf 26940786647049) (lf 1613893) (lf 53332690051153) (lf 3326221))) (node (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446959) (lf 129207314768067) (lf 9150666052579048063144)) (node (node (lf 10805813403) (lf 136353804124246) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 1008921229322191048) (lf 62129856897103)) (node (lf 11208532131) (lf 106115691405471) (lf 6241869901) (lf 16712016057)) (node (lf 8560118005452542083208) (lf 125358017388738) (lf 141302345474257) (lf 3211553)))) (node (node (node (node (lf 145140367032329) (lf 3277119) (lf 145140367032329) (lf 145140367032329)) (lf 3020251173) (lf 127007486173379) (lf 59380406698052)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 1080961229026328744) (lf 15906513101) (lf 130857655943338)) (node (node (lf 6375858207) (lf 136355548954736) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 52232641470535) (lf 1080995317913600174)) (node (lf 56627600613411) (lf 106115691323553) (lf 1135028616763637916) (lf 7382745150))) (node (node (node (lf 1433759) (lf 3195229) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 114912455614601) (lf 60480052543526)) (node (node (lf 7969822190145161576584) (lf 126456320278586) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945638) (lf 14966989007) (lf 68726792429613)) (node (lf 35736342732825) (lf 11658900736126696767532) (lf 136904298930391) (lf 132507192074417)) (node (lf 100617059360931) (lf 9445602263833815416992) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 12175256455500821782594) (lf 132506789404873)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 62128917192777) (lf 139104396091565)) (node (lf 1008894837821505688) (lf 35738356211743) (lf 122610379350219) (lf 811091)) (node (lf 252227970163589128) (lf 6778560579) (lf 53332622934048) (lf 3260687))) (node (node (node (lf 10256632915856673923090) (lf 128654135607336) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62126769446953) (lf 1679437) (lf 1925227)) (node (node (lf 10805813397) (lf 126458870415456) (lf 10805813397) (lf 10805813397)) (lf 1116998273120780456) (lf 745555) (lf 7449960551)) (node (lf 1351717) (lf 105015911309471) (lf 68725718605853) (lf 2072701)) (node (lf 58827831861283) (lf 56629748359235) (lf 9445746397716005191840) (lf 3227941))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (lf 102815948431523) (lf 56630687948871) (lf 7181475939)) (node (node (lf 118207768879251) (lf 1572928) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 6241787981) (lf 61030076801067)) (node (node (lf 14832607389) (lf 126459138850916) (lf 14832607389) (lf 14832607389)) (lf 34638710399027) (lf 5839151123) (lf 7449927727)) (node (lf 95119098552483) (lf 35738356228145) (lf 68725987057693) (lf 17249050861))) (node (node (node (lf 368669) (lf 3162439) (lf 368669) (lf 368669)) (lf 7315267629) (lf 1035945575865442498) (lf 130307766132933)) (node (node (lf 252215324504653832) (lf 125356540198966) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840803) (lf 5436465227) (lf 68726792478821)) (node (lf 10671579287) (lf 103366643761306) (lf 47834259308566) (lf 62129856946225)) (node (lf 56628540137507) (lf 141300197728441) (lf 53332690001999) (lf 141303956250849))) (node (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 128107668971721) (lf 128108608413863)) (node (node (lf 10404224882845128286226) (lf 109964048269376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 14966972615) (lf 132507057873101)) (node (lf 10625756950164884652056) (lf 139101174472891) (lf 136904298930377) (lf 132507057856689)) (node (lf 1035923583082487970) (lf 5570617411) (lf 122610245099727) (lf 3227913))) (node (node (node (lf 86321931657363) (lf 128653061865496) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 129206509478091) (lf 132506789388457)) (node (node (lf 6241361947) (lf 138551887888456) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 123709085573321) (lf 9298226494919463764140)) (node (lf 2885984291) (lf 4228341807) (lf 999920078253801626) (lf 2040037)) (node (lf 128104984289447) (lf 11953940561512800755778) (lf 141302345490653) (lf 3227925)))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 113812943986883) (lf 6913024067)) (node (node (lf 100615985488019) (lf 1835104) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849705) (lf 7315628109) (lf 495454789460115498)) (node (node (lf 4228128799) (lf 128658296356966) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 5570600981) (lf 132507192090799)) (node (lf 94569275629730) (lf 292768064666533920) (lf 123709890977997) (lf 16980484285))) (node (node (node (lf 1417373) (lf 3162443) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 40136872591368) (lf 130307497435301)) (node (node (lf 119307817394327) (lf 136351656640566) (lf 119307817394327) (lf 119307817394327)) (lf 34638441930803) (lf 6375989323) (lf 68726792478765)) (node (lf 14966579351) (lf 35738222026781) (lf 122609976533143) (lf 62129789599792)) (node (lf 10847144912193109418018) (lf 141300197695665) (lf 6510338079) (lf 1157563659344281824))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 1712209) (lf 130307900350637)) (node (lf 123705863954585) (lf 139101174472861) (lf 1117012018962432152) (lf 132506789224625)) (node (lf 26940786663461) (lf 13624713411) (lf 1008928926440472734) (lf 3244301))) (node (node (node (lf 30238247673875) (lf 102265856147496) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 4093878293) (lf 126458199326806) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 132505178579145) (lf 7584211051)) (node (lf 6644097059) (lf 96111964126363120197550110) (lf 1810525) (lf 17249018073)) (node (lf 6789194545579406164104) (lf 112163609419970) (lf 123709890961617) (lf 3195163)))) (node (node (node (node (lf 40134926082057) (lf 3195197) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 127007486189767) (lf 1876069)) (node (node (lf 819742003801809042) (lf 1966192) (lf 819742003801809042) (lf 819742003801809042)) (lf 132504104607917) (lf 15906480331) (lf 130857723322570)) (node (node (lf 6375596059) (lf 131957099724906) (lf 6375596059) (lf 6375596059)) (lf 270248416591036442) (lf 50583038361620) (lf 131407411994799)) (node (lf 1368103) (lf 106115691421881) (lf 139103053766813) (lf 901214))) (node (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (lf 11879686309) (lf 119310502125765) (lf 56631493189671)) (node (node (lf 7969714099905612644488) (lf 117660227125306) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 7449862223) (lf 68727060930637)) (node (lf 35736342749209) (lf 68723839311917) (lf 999917878962077846) (lf 132507192107185)) (node (lf 100617059377319) (lf 9445602264933595545760) (lf 6376054863) (lf 1157561459784024256))) (node (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 58829979623499) (lf 128108608659657)) (node (node (lf 120407194820755) (lf 138551351017536) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 53331750395977) (lf 132507057823949)) (node (lf 123708011454621) (lf 1564735) (lf 423388948615282714) (lf 9445818464107209818288)) (node (lf 31338833158153) (lf 4899512387) (lf 53332690051105) (lf 3162383))) (node (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605737) (lf 981897982156300482) (lf 9150634525732254580904)) (node (node (lf 10537361557) (lf 138552827412566) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 1080978823360118984) (lf 62129856897071)) (node (lf 11476967587) (lf 106115691372719) (lf 8389369947) (lf 16711884985)) (node (lf 8560118009301034123400) (lf 125358017413317) (lf 123709890896033) (lf 3277089)))) (node (node (node (node (lf 110512261243017) (lf 3309887) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 127008023044291) (lf 59380406698020)) (node (node (lf 18143619768341) (lf 105565330604086) (lf 18143619768341) (lf 18143619768341)) (lf 1080969475564880044) (lf 14832738501) (lf 1941613)) (node (node (lf 10805829787) (lf 138554572243056) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 52232641470487) (lf 1080995317645164718)) (node (lf 30239724216359) (lf 141300197744817) (lf 1135030266232406172) (lf 7382745150))) (node (node (node (lf 1695903) (lf 3211615) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 128107668906183) (lf 56631426072614)) (node (node (lf 7969822190145161560200) (lf 128655343566906) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945622) (lf 16040730831) (lf 110016382146554406048989228)) (node (lf 53328528777241) (lf 11658900734477227884572) (lf 123709622509721) (lf 141303419363537)) (node (lf 127005338427555) (lf 1597507) (lf 123710025195727) (lf 3219847))) (node (node (node (lf 1677893651) (lf 109961363914776) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 12175328513094859710530) (lf 132506789404841)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 12396644407632502292552) (lf 139104127590605)) (node (lf 1008911880453079196) (lf 4362592311) (lf 122610379350171) (lf 811059)) (node (lf 252227970163572744) (lf 5167980613) (lf 436900847076114464) (lf 3293455))) (node (node (node (lf 10256777031044749778962) (lf 136350717116456) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11215908654132681343016) (lf 5167996997) (lf 61030211084387)) (node (node (lf 12684894365) (lf 128657893703776) (lf 12684894365) (lf 12684894365)) (lf 1116998273120780440) (lf 680003) (lf 61030076833839)) (node (lf 55528088969251) (lf 864796144030826654) (lf 6510321741) (lf 68726792364093)) (node (lf 10994520702001000833058) (lf 47834058006599) (lf 9445746397716005126304) (lf 3309861))))) (node (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (lf 129204227498147) (lf 12027664488512367419458) (lf 6778806339)) (node (node (lf 100615985504407) (lf 1638472) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 7315529805) (lf 495455339820105802)) (node (node (lf 8117414157133615939732) (lf 128658162139236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399019) (lf 6107586627) (lf 110620845065368920025317422)) (node (lf 125905424130211) (lf 35738356162593) (lf 8389369933) (lf 17249050813))) (node (node (node (lf 630813) (lf 3211591) (lf 630813) (lf 630813)) (lf 4094009381) (lf 1646665) (lf 15638241477)) (node (node (lf 252219172996694024) (lf 126456051843126) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840787) (lf 5436465223) (lf 59930565189709)) (node (lf 12819095707) (lf 104466155389082) (lf 51682885550102) (lf 62129856716849)) (node (lf 56628540203047) (lf 106115557105825) (lf 6510338135) (lf 141303956250817))) (node (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 117660629778496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 16040714439) (lf 132507057873069)) (node (lf 10625756967207516225564) (lf 139100906021037) (lf 123709622395033) (lf 141303419347121)) (node (lf 1035927981531660455) (lf 6644359235) (lf 122610245099679) (lf 3293449))) (node (node (node (lf 10470203538) (lf 131951596797976) (lf 10470203538) (lf 10470203538)) (lf 16040452263) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 2214830101) (lf 119861129461846) (lf 2214830101) (lf 2214830101)) (lf 106115288719529) (lf 132505178595529) (lf 9298240007367613317292)) (node (lf 3422855203) (lf 4228341791) (lf 122060556427418) (lf 2072805)) (node (lf 128105521160359) (lf 125907571876035) (lf 123710025212065) (lf 3277077)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 118210990497987) (lf 6913024035)) (node (node (lf 118208171532435) (lf 1867876) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607919) (lf 14027432139) (lf 131407546245323)) (node (node (lf 6375612447) (lf 131956831289446) (lf 6375612447) (lf 6375612447)) (lf 279256166205636650) (lf 6174687300) (lf 132507192058063)) (node (lf 125355601207458) (lf 292768064666468384) (lf 139103322218715) (lf 16980353213))) (node (node (node (lf 1679517) (lf 3195211) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 43985364631560) (lf 1062977070777794724)) (node (node (lf 119309428007063) (lf 138550679928886) (lf 119309428007063) (lf 119309428007063)) (lf 34638441930791) (lf 7449731147) (lf 68727060930661)) (node (lf 14966841503) (lf 68723839311931) (lf 122060287959238) (lf 62129655382064)) (node (lf 96218610196643) (lf 141300197630113) (lf 6376087639) (lf 1157563659344281792))) (node (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 120407060603027) (lf 128655746220096) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 53331750412361) (lf 139104127639757)) (node (lf 123708011454623) (lf 864795044787617948) (lf 1117015867454455960) (lf 9445818464107210014928)) (node (lf 26940786663433) (lf 13624729795) (lf 1004422578034032798) (lf 3260685))) (node (node (node (lf 47830433718291) (lf 105564391079976) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622121) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 6241361941) (lf 128657222615126) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 132506252353741) (lf 62129856929871)) (node (lf 3422904355) (lf 106115691405495) (lf 6510321755) (lf 17249018041)) (node (lf 8560118009301034123428) (lf 1026932878649893058) (lf 141302345474265) (lf 3277083)))) (node (node (node (node (lf 145138219417609) (lf 3277117) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 127008023060679) (lf 59930162520133)) (node (node (lf 963857191877664914) (lf 2031736) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607913) (lf 14027432133) (lf 130857723322538)) (node (node (lf 4228112407) (lf 136355146301546) (lf 4228112407) (lf 4228112407)) (lf 279255615845777434) (lf 6174572564) (lf 1080995317913796814)) (node (lf 25841275035683) (lf 106115691421857) (lf 139103322218701) (lf 901182))) (node (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (lf 12685025453) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 7969822190145161576596) (lf 123157785346106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 14027448523) (lf 68727060930605)) (node (lf 53328528793625) (lf 68723839311901) (lf 122060220711062) (lf 141303419363561)) (node (lf 127005338443943) (lf 9445602264933595480224) (lf 6376054815) (lf 3162371))) (node (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 58829979639883) (lf 128108608659625)) (node (node (lf 120409073901723) (lf 117661166649416) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 62127843418185) (lf 132507057823917)) (node (lf 123708011454617) (lf 35738356244535) (lf 414381199000682522) (lf 9445818464106941382832)) (node (lf 252227970163589156) (lf 55530236715075) (lf 53332689952801) (lf 3211535))) (node (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 1053955576194228418) (lf 9150666052579047833768)) (node (node (lf 12684861595) (lf 123159932829786) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 1080987069898670284) (lf 7584211023)) (node (lf 11476983971) (lf 106115691372703) (lf 6241869853) (lf 141303956185273)) (node (lf 8560118009301034107016) (lf 1630279) (lf 9445746397716005191888) (lf 3178789)))) (node (node (node (node (lf 11275534473) (lf 3350935) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 127008023109831) (lf 55531914428452)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (lf 3959873587) (lf 15906611405) (lf 62129722712165)) (node (node (lf 10805829783) (lf 138555109113976) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 52232641372183) (lf 1076488969238724782)) (node (lf 56628003282983) (lf 141300197744801) (lf 1826911) (lf 141304224686305))) (node (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 128107132035269) (lf 60480052314150)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (lf 252231819058266134) (lf 13893198023) (lf 110016824881924623630434348)) (node (lf 53330676293661) (lf 11658900736126696652828) (lf 136903762043081) (lf 132507191877809)) (node (lf 127005875298467) (lf 4765294659) (lf 123710025195679) (lf 3227907))) (node (node (node (lf 1946329107) (lf 117657945423896) (lf 1946329107) (lf 1946329107)) (lf 11745452199) (lf 12175328519692063703115) (lf 136904835915977)) (node (node (lf 1286173) (lf 128656283091016) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 12396716465226540220488) (lf 139104127590573)) (node (lf 1008911880453079192) (lf 4362592303) (lf 121510733373595) (lf 679987)) (node (lf 97318121824421) (lf 55530505183301) (lf 53332622835744) (lf 3326223))) (node (node (node (lf 10256777044239291965458) (lf 138549740404776) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11216124826914795126824) (lf 6241755211) (lf 61030211084363)) (node (node (lf 14832378013) (lf 131956428636256) (lf 14832378013) (lf 14832378013)) (lf 1116994424628641944) (lf 679955) (lf 7449960527)) (node (lf 55528357437477) (lf 860289795624386718) (lf 8389402717) (lf 8389492828)) (node (lf 10994736874783114616866) (lf 56630151028807) (lf 9445746397715736690848) (lf 3211559))))) (node (node (node (node (node (lf 141841429446674) (lf 3178801) (lf 141841429446674) (lf 141841429446674)) (lf 129205167038635) (lf 12027736546106405347394) (lf 6778806307)) (node (node (lf 118208171548823) (lf 1753174) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 6241755205) (lf 495455339820105770)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 6107586579) (lf 132507192090855)) (node (lf 125905692565667) (lf 35738221944865) (lf 8389369885) (lf 141304224653533))) (node (node (node (lf 630829) (lf 3227975) (lf 630829) (lf 630829)) (lf 7315234853) (lf 44535120453701) (lf 15638241445)) (node (node (lf 252219172996677640) (lf 128655075131446) (lf 252219172996677640) (lf 252219172996677640)) (lf 11289668611578869858322) (lf 6376005711) (lf 59930565189677)) (node (lf 14966579355) (lf 1548349) (lf 122610110881943) (lf 62129789829200)) (node (lf 10846928735012546469922) (lf 141300197728433) (lf 53332690001951) (lf 141303956119745))) (node (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 102815008792731) (lf 123158187999296) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168998) (lf 16040845519) (lf 139104127639781)) (node (lf 123705863954589) (lf 139100906021021) (lf 136903761928345) (lf 132507057660081)) (node (lf 1035927981531652258) (lf 3615931174303144902723) (lf 1008928926708973774) (lf 3178765))) (node (node (node (lf 10470228117) (lf 1376296) (lf 10470228117) (lf 10470228117)) (lf 16040583343) (lf 129206375243971) (lf 136905372803273)) (node (node (lf 4093911069) (lf 123159664394326) (lf 4093911069) (lf 4093911069)) (lf 106115288719513) (lf 132506252353743) (lf 1957999)) (node (lf 2886000675) (lf 4228309039) (lf 120960977551514) (lf 16913465572)) (node (lf 128105521160357) (lf 125907840311491) (lf 141302345490649) (lf 3227927)))) (node (node (node (node (lf 13020446866) (lf 3195187) (lf 13020446866) (lf 13020446866)) (lf 129205167022243) (lf 127007083520195) (lf 7181459523)) (node (node (lf 118209782145171) (lf 1884262) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 13758980293) (lf 130307900137643)) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (lf 279256166205636634) (lf 6174687252) (lf 132507192058031)) (node (lf 125355869642914) (lf 292768064398032928) (lf 123709890977949) (lf 1153060608667254972))) (node (node (node (lf 1679533) (lf 3293515) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 43985364615176) (lf 1892455)) (node (node (lf 119309428007061) (lf 105565599039546) (lf 119309428007061) (lf 119309428007061)) (lf 34638441930775) (lf 6375989319) (lf 62129722662989)) (node (lf 8191210140627843104918) (lf 68723570860077) (lf 122060287959190) (lf 141303419363565)) (node (lf 100616656707747) (lf 7121298999747529801888) (lf 6376087631) (lf 1157563659344150720))) (node (node (node (lf 5570224147) (lf 3342703) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 8560262142083443753096) (lf 130857387475110)) (node (node (lf 120409073885339) (lf 131954281152576) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 62127843434569) (lf 139104127639725)) (node (lf 106113677893785) (lf 1135011022429847708) (lf 1794139) (lf 9445818464107210014896)) (node (lf 31338833174537) (lf 111063963566275) (lf 1843297) (lf 3293453))) (node (node (node (lf 30238650343447) (lf 109962437656616) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 129207314800843) (lf 9150666052579048063176)) (node (node (lf 6241624093) (lf 131955757547606) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 132506252353737) (lf 7584211047)) (node (lf 6644129827) (lf 106115691405487) (lf 68725987057755) (lf 16712016089)) (node (lf 8560081976655523119240) (lf 125357748953282) (lf 123709890961569) (lf 3178785)))) (node (node (node (node (lf 145140366901257) (lf 3309885) (lf 145140366901257) (lf 145140366901257)) (lf 3288703019) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 963870386419851410) (lf 2064508) (lf 963870386419851410) (lf 963870386419851410)) (lf 864788446912544936) (lf 14832771277) (lf 129758144315562)) (node (node (lf 6375596055) (lf 138554169589866) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 1761367) (lf 1080995317913796782)) (node (lf 30239321546787) (lf 141300197744825) (lf 139103322218653) (lf 770110))) (node (node (node (lf 148439304618014) (lf 3342673) (lf 148439304618014) (lf 148439304618014)) (lf 15906250925) (lf 119311039013063) (lf 60480052543558)) (node (node (lf 7969822186296669536392) (lf 125356808634426) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 14027448519) (lf 68726792429645)) (node (lf 53330676293663) (lf 11658630518499585654812) (lf 123709622509769) (lf 132507192074449)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 105784551419033653416149022) (lf 3187075))) (node (node (node (lf 84672462880915) (lf 1245208) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 58829979607107) (lf 136905372803303)) (node (node (lf 120409073868947) (lf 123158724870216) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023607) (lf 62128917192781) (lf 139104396091597)) (node (lf 864779649745649816) (lf 4362592315) (lf 423388398255423514) (lf 9445818463007429755056)) (node (lf 252224121671548936) (lf 5167947843) (lf 53332622934096) (lf 3244303))) (node (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446957) (lf 1053962173398221003) (lf 9150666052578913616040)) (node (node (lf 14832345243) (lf 125359358771296) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 712787) (lf 7584210991)) (node (lf 93469629776035) (lf 105015911309487) (lf 68725718605901) (lf 1153058409375531192)) (node (lf 1400875) (lf 47833655337027) (lf 8302034753247350751392) (lf 3195173)))) (node (node (node (node (lf 13423018121) (lf 3195205) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 963883583378350274) (lf 59380406452260)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 3691405347) (lf 8707854109071898132676) (lf 68727060930667)) (node (lf 12819112095) (lf 104466222637210) (lf 51682885648454) (lf 1974385)) (node (lf 56628540153895) (lf 106115557171377) (lf 53332690034775) (lf 141304224686273))) (node (node (node (lf 13825851550) (lf 3318163) (lf 13825851550) (lf 13825851550)) (lf 8707709976289488486564) (lf 128107668906181) (lf 495452590436827174)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913847318) (lf 14966972619) (lf 132507057873125)) (node (lf 53330676293657) (lf 106115557187757) (lf 119311441666201) (lf 141303419347177)) (node (lf 127005875364007) (lf 5033730115) (lf 123710025162959) (lf 3350935))) (node (node (node (lf 1946361877) (lf 125354526933016) (lf 1946361877) (lf 1946361877)) (lf 12819226795) (lf 113813212455107) (lf 128108608430249)) (node (node (lf 1946378261) (lf 131954818023496) (lf 1946378261) (lf 1946378261)) (lf 66524816023593) (lf 12396716473473078771788) (lf 8855504637150434525356)) (node (lf 1335331) (lf 4362592287) (lf 122610245001371) (lf 6577340466)) (node (lf 101716168335525) (lf 6778593349) (lf 53332488618016) (lf 3178773))) (node (node (node (lf 87421443301523) (lf 1490998) (lf 87421443301523) (lf 87421443301523)) (lf 11216124835161333678124) (lf 7315497035) (lf 61030211084331)) (node (node (lf 12684861589) (lf 136354475212896) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 6107619411) (lf 7449960495)) (node (lf 1315075283132653602) (lf 1581121) (lf 6510321693) (lf 8389492796)) (node (lf 102816082665643) (lf 56630687899719) (lf 9445746396616225063072) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda591c23104252c86129825105712c7e1b48b1d8b561e5a3e7c029107e1f3a58dc5ad09fe147a58cc7590c312c5e08085f6962b1a7c3bf4b1382a60ed2588c41514451ee63dc8006961f15ac2b049c987ea27243c947c984f600a43e48808961b180431b875f07870f0c2024b0b841a0c72584c75d14c9207e42a881e960f19b42a3877680a7014c0798064960b05cc0c74b03803602c2580c17506392bfe2b7877c95fb068c306863895f7168457cc6f90f2524ce26e8933006d2bde2d0879295eb083c18e4af38a6e2bc62ce852c95df046c078815895db07dc4ad4ae795ce18da575c3270efd2ba635f86c10ecd2b9e3ac852295cb1ea4277875493870c9418e80f5127d214e36a89c29047214c4114ae3836e0b1a570c1b714112b7e14e8361061d2b76497879515b70d5c44d4ad9837a0b3a56bc3ff0a492b562c1878101ce1762569c36915a316d43cb4acf883e12dc2628750959b0de44ae45978b2a165c0184acb8ada16845364ac9894a147a1a6c02d005e0d32563c375010a0b22562c49909e12b0e3008a1495830a741aa82b8957f13e45304abd825214d255dc6010c06242a3e9c8530fa52ae61e58474956f00dc03c87d910961fa255ac69b0ef92ace13c872c956313dc5304a278c06289a557c56b0ef92ab613c838e9557182437c8a7693c31b9c4f04a1994321e52554c36105752a9e1ef8428954b002c20d80930a692a8e3568a1495431ab4286875914292a7e1ef8514953b0bc41d74a9b87ea14b254cc1b10c912a5e26c8428952b0d5c3ca4a918d3a2a42549c6610ead2a46301861a951f0adc31e47d78fae00da546c3ff0a452a2e1b0879695131a7c3be4a878d5a1df2542c71b0d252a0e37486090c6d0e061c085d8950327ac3a94a7f93d61a4a53ec6ef0f2529ee34d861894f310144b3c967006d29de0cf863894eb13642eb4a7381120b9c05c4a71811202e2537c4f7142d29b609f85d894d70c9c3c04a6984f20762533c4f70a412996039852094c709e43944a6187be143252fc6e70ea1297627b850c94b71b9c31b4a598dd61e4a52bc5a50bad20ae27b850e8f8f00a422c882b0f8d29560de864e94a706f43264a5186ae2612527c6eb149b16943c94a4b86b60ae24bbc3df12ed292614e82ba948f13643934a4589b21cb2521c3dd0c3129062ce8560947f01cc1aa82ba947b0d6c1c54a3b827e0d5c1c54a3989f613f449a4a378c061a941f08618946b0a743af4a338dce191a518c603145f1a7430c47b990aa1ee24a2c6eb0e4d1eee3dd83d912891f563ea80368723089410f8390945b1a2c343847f08b128ae37c89da94531be431c4a278d3a2852512c4f70b4a147a511c65f0c8d28860db82ce943f1f1c0144a1d86a61e5250dc6a30ef91ede2be877c8f6b1edc3da4a1986a60c9c1da4a1787fe147a50ac3df0c31284e01b87050fb620fc426482b90a620aa508c3cb091e0fc24ddc4ed1375283e1728a0d836e07ca4bcc34b12f1282e38781bb0c91282617282c693cb10744f246e3893a00c42cb86e2940f126c1f54a038836280c32385350e1e1c34502c091007d280e006841b0c8e193438781c09403126c1f849ff8e1e1d524fec013014d27ee2b485610a6a01542c980d893f314bc21b853493ef047409483b49287164c4a149f5882e0f3a4f9c4c1096a1d524f8c5450bf927be209864693db16744f5c6e70f2527a614a83b093cf06bc16549e58e1a191a4f1c4150a6127860c9864e93bf0fd432749dd86c226524edc35b0f2927660c9864893af0d6c3cb49d584f2076a40cc03706d61f64425881893a7064c31e481390aa204a4e8c609139f0ffc31b44a9894e12a24e6c289075d1f7642087bf806e1efc3ee49cb89b217724e4c59d0a69271e2ce83f50a69271606b832493871b4c01849c18e021e4a4dfc69b0efd26f636b875693771b4c3ab49a18dae26824dcc6010ebd26de37789b58c0218da4d9c6010dde18e24d8c36d059126be0db8648935b1c0c3ca49ab882a191a4d4c263007d269e2d485dd095312a43c949a58a6e14ba4d1c5b90a5d268636c8030933f1054299499d864e0c7a31fc6f90c7d266e096837a93331e5c25987948fd721543f5499786a626562d2879693270d0c18f499186a61e5a4c7c6f50f25263614a83b693170cb43c046dd8dba00c24c4c59d0f25261e0db82ca930b16843cb498389de17f24c0c5c50a6925fe2ce879692fb1b9c3ca497b88e215a24bcc349006125de26c842e92eb182437c863692e71bbc3ca49718eb214424b7c3fd0c6d1ffe42887fe92db147c258879292d7100c28f84b30c6d25a620a864c92cf1f5c413c851104d2596304875e92c70f7c30e49618c02186a4afc4f90ebd2576262895692b7180c34e868692b3180c351868492af099c01f49558c061a2a4a9c1ff064125460d181a5125324a4003494f81ae15924a6c371063d252e1ec8618929301cc15d4947833e0ae24a2c7b9000d250e2c8803092830d1c498493f8d2a1a6411e8493006124f613181768fab1f5449dc0290f931eec3e449398dd218e23dac7b5000d24de2388696926b001c01487b510a61f1a499c7d310a620ca498c6cf0d9a00c2497c3610f2924b620a852c9257102c23583ce925300dc3dc88550fa9249e3ea8036924b0f2c3494923811214c2490c1b70c99247e43f82d71105) (ReplayFast.packedGroup 6 0x265444387970b3a153c03e82e311ea215c0448c15158e14d429783730a7e2ffc442888f0c02258a03ec995110e1e5c2d5859d0f2a12cc3738bf3124e00dc19e884d17fa221460d885700fa0a7415c819f03263064447407d97e616ac2598bf700fa143c2bf8b0c983714fc29780690112292443f433d8a161f4c493803710221eec40082a50086011402e82bb067a0c3a0ebc89706a60d941b0836306ae21fc4418765111a305442b8c1b05c6075c60ec17b02fa176a60dc5a909521e4c2eb86e70dea1bf42b5889311221b04349846917f325e43c745db8fa6249c5df85db181e143a2edc05f00b6287c1eb87b88a131f8449341d7912e0d5c4418765111a0d8443f836306ca0d4c2a785db182a215c0eb89a70f261b9c284850f0a2215fc1ef8885161a270437a84b1111e224c28f86591356221a586c927006e2fbc3dd8801109a0a945fc45098eb213dc30e807d0a122fa24d3c36306c20d942ce85a90b4a1e4449387bf110e20a403e850f0a221eec2e983df054a02844428b0d00d22cf4447407d8fae1f9c49387eb0eb21d7427e861b00fa028409d8bef018a087418941d780b6142c3dd89270b52269c25489c10f26026c04f888f0dce12c429081d7085a221c0c988851833105432747bb982e1d7c30e82a30f75305e30386050f7130561738c150591176e1ab888306c221fc1b1836506a6225c1938303182e215c5fb87931832306c287875f0ad615fc30186010f1e224436088930dea00dc2ed8801109a2fe260dc7590c36187411485090bb2175c07384a917dd306602f805b0a161d7c30386050f721ed43fe8811067b306419e4bf78b5216943e98927006e1f5c40888010fce306419e8bbf01ce03ac5fb850e9833088411481d50c36258430381aa982f0b9c1d8826b03aa064c1668c1580d202246028886982723e437c88fa982323f437588fa981f13ec27e87b8981b1f4c49387d7000e287c5df83d698171924604c1750421301e1e8850c980b16945334c0397fe14d4600c5c3007d278e29f89e297ff107401f4bfd87be258c5fa861f0c0618045df86b10e092fee1ef851097f31d7c30186070c0206ac382827503a92fde27e807d01412fd61ef850d0eb2258a5f9c24704a207525f8c78f0aca2fb61938bec97df1f4c4938a1f177e0f8428a43d789f60f5c2864bed817a0c3a5f5c2bb16422e3403d4be98952175a5f3c3df0c3d2f9637788ca97c7233452c88ce97c3241c375890497bf233437588ce97bb180c4764bdb840a1a525d5c1210769176e49380371276213438286af09ae187c396848704d62eac2ed4bd9802607625ebc09f03b12f56009842e97a71abc26b87269733180c37f8b9897a312fc55c44a39116225c44484a3179f1d9444644a38ada13e42d085530f2e03041b1830b09452f36302845a9797182c306892897931bfc3ca4bc78ae22e225e2c4150cb22f0e383864697831bac4974bbf8afe15ec49d450b8eb2142c30e4bbd8dde24ba5ddc4fb09fa1ed25dcc57b1759141e2838006976f0ef42044bb586ca1e5a5d9c0890a5d2ec60a085de975f06740cc8928975b134c2eb4bab82620ed25d4c6d10e992e9e13c8388974b0b9c5d1c08905912e860ed81d902c206aa5cfc2790e552e7653288a8973709bc3954b998c36249c352893a972f0d941b187d4972b01a41644b9386c61e4c2588967080d2e165c280c297230f642034b8f8d4e20b25c6c7e70fad2e2e0a087bd0fe52e261f0850c970718145c14b8786ae1e5a5c2c7eb124d128e2b6875f0a1e154c2a886050c0e175c02284a312512e0e30389289703220c16f886691eb219c16c887e860f0c1c2a948e591ca23d42d688e691cb16842d288e496ff0a7415c4b7d8972130c2264b7b841e270a5bcc4d709a21f525bbc8a70d46228a5bac2e30026076a5b9c12102b12dc6130826502ed2dbe593869296bf19643234a298c1228a256dcadb16bd2db61ab836111352b6e3cb8a8b15b52dae5458b69915229644534b678dd21a125b2c12701b12d8e55d8b618d4618625afc8af13ae22625adc6030c3117265ad89130d46241a2e3c5c90076171a5aec7350e7e1a4a5adc69f0d5a24124c9c08f05912156115869490a31df4356888c909700b406c483982e620e2422c2ef10fd20fe34982310d3120e6116818a905f0a741aa82d3128d20b60be8960903b0db44c94029903a00a201bc83f006d203e41f882e8f8b20fc3e247cd90961f323dec84b0f79202e425880a800f214400347f990a21fe23f3c8510fcd1f8e42887e28f8721443e142a790aa0a9a401c85510891fde42a88388fc3215441647db90aa200a3ecc8550fed1f4642a87e0854f203c15340378fb600da3e6c7d9006d00a63e880288f971f2c01447bd8f9a00a2003c7bd000d2d66301895e96af1ba44e8463f8c1218fa583c2f7160d2b1e1738ac6960b08b45824ab9891e2ae25aac75b053e05fc30d4b538206166c017835096a3006c05c4b4f883a193a5a6c5fb0bea05542a54b4b88de1a4a5a4c14f07712d1e26384b90ea92d163a784bb0ead2d0e2378560968311bc3888692967f006c2264b3d882a14d259dc26106392ce61b38794966f006c05d4b35831207d2599c0f107652cc625b8646965f0f941e74b2d82360c7a595c127063d2ca627685fa964f1b0c3628030964b081c18e47d38fa6)) (q (ReplayFast.packedGroup 6 0x2e1c4cc8795132a16ac443878710ae093443f859d011214d41fa8765111a0f7c3dd8bfd085617540e8838e8f0f0d5c09f8a3b071e0cac194826d124e2efc49d84d30bbd06ae44a888b10ce0dfc3cf8893035616742d085ab0b52169444488870fce215c4d387950f0e1bbc47a888f18170224605841d0a691e1e3cf88930dd622443738857110e1e1c2378c0b10fe093614e82bb17d613f4021804b049a143a605c2e717462e4e1ba8c0a934f0d4c1b08ba510fd1f9e44584d9084a0264009854d153610b20d5c4d9177229d43cb87930afe319c37a8b9704ea2dd4113872c80fb2254445889710ce074c442807d05a22e0447a82d905c61e7c42b8893134e215c3cb879306a60d941b186ef0dea1f5c5d187e7110e299c292807900062e4a03ec8851116225c0e9807d10ae05bc1b0835710fe220c3cf88930356269e2ce85a5110e213e29f8bb283570d5c441885706c221fc173836306ca0d4c43387930dde1bd43b28c3f0fae22345d187e70ffe221c0d584f70a4a2efc28683bd172505be3cb89950b3a306c443407d9116219c0e9807d0f66220c38f8357159604fc51d879713321e544ca838f06560ca42d5826d0bb6249c3df8001000a0a8c3f58829109e0314202831503f205bc0b3863b0e0901f644b886706fe1e7c4498c730eca223403e892f17a61e544d3827517ef1ac439449a78b5230fc1b185a10b56176c49d817b00be2fdc4d3407d8b4216a42d587910dee307403e4c758c1a066431c4c7390ce2a2c3cb879306ca0d8c37786f5124e1f5c3ff8765111a06ac2ed8bbf02f6181c2eb87210c3506ae13a86b102fa07540d5861a98cf1e5c3c985dd06ca0d8c37a80e918cd31c62d0888898df0fdc6354c4f989e050a636c6b30e4d31ae280851e98d309d435a872898cf05042ee4c6589fe1d7a631c3f518c313dc28f49ab8cba26aa045c03f01160b2262fcc0f104a10121e2c3c5080d31761e984088f0f1a4c3c38560826b04d43ea4c5b808a0c5262cc4bd08e93146628856098af135c2eb4c5589b229d407485dc98a7154c23e855698a3049c2b341418282313e3e687f2989b06fc3274c4b8c8e240a624c013176f10b45db842e988f194c4d5424d862a0c3c10d824d177e249a183c1f70d29074e18381d2988b0cbc3bf821d06192e6e37b8b9a987f0d941b18926905b1ae44164aa9853a2aa2605c373007d2fd63cb836306ca1e043be85d709460cbc24287d487af0c3418882a501890c1e1eb888909f2222c2d0857d0f2e0c1c3c04bd7865e1e021ebc88b07ae22546058bd70f2d0f5e1eb888b10ce23d416f82e3187e215c445857d132a1e543cb8999110e1b9c2ce85ab011214bc29a853f0f021df419783310d362ec45fa87030dfe1bdc4478891112610743288c438e9a1a4c620c48d09e130fe1b18365187b15f43c0877d065e0cc45d84c33865a04fc1c543d787ae219a5ebc88b0b4a221c2d485ab0afa1df434d878106620cbc619893b124e1e5437387030dfe1bdc44788911126195c5eb4c0b86ae220c1b0887f05d20d8c1b283530afa0c043c0877d064e0cbc198869b076230cc49d89270b521e4c4e086e70dfa1bd444788911126195c34a8293051a302a619c6b70ec622321ebc88b0afa1e043be898b09460c9c19783310d36220c1eb89950f2a1e5c44386e70b5630f45fa884d0e061bfc37b888f1122224c3288bd78d261d344f289ab186521362be89270fa600dc2ed893b100e213400080050d661aa4242848904fe1c142ef8515175e2f5a5fac6e7111a214435b8bf5112624ec44289270e06300c4474c3d8afa1df42518781064e0cbc198898b11060f5c4ca88870f2e16ac2ce87950dce215c5d882410e061bfc12886f7111e22444498c3d16fe21fa61ec69b0602306c4428bf5111a194432481bd0d2a1d3c11582109763128c3e98c370fde12145d84bf597ea0f7c35b817b147214321ebc69b0afa0c041a9836506c6249c49d83d70d661aa42428489112622442eb85df0a1a1e44098875909fa303c1da815f05260a3410886950e0e223c5d78638821f043c02580c49877045408580a48b4704642d18926975b16045d645258a4a147c02780789873010c2818520986f24ec61b8926899b13342ee4c378b52128c2548581186b2e2c2ee4c3388d213c20d5c16b035530c63f680c4985f1a0c0fe4c2d8cce1dda4b6c5b312d930ae258851e97d316cc4e044a38b522fa20e9c4a3112e074c614c7611129309e3018890984b224c611c6ef111d30864488bcf8dd6224a0ebc05f014d074e44b888b10ce075c5e787950f2e2654259859d0b56221c0e9888317021eec0bd817d161a09b4128838f16fe175443f8bfd183f04fc42b4bfd98360224442853507be0fd42144b0d8fa6249c5df8c0f0a1e14341f083d9143e01743dc47bb97e6249c01b884d17fa2c3442b813f07160cac1948bef00b6142c3dd4b0d9836221219ec19f10fd074e43381d7132a221c3cb859d067a05ec0be8b0d05c623d40e98857011214d429783f50a7e221460ac3df08552c364ca88870f2e16ac3ca84b30dce2c3442b85db0e061bdc1238251111e224c0ec8013110a300e32c89aa961b26544438795161a09043818251111e2dfc43f8089158e300a586c995110e1e5c2d5859d0f2a12cc4938bbf183622141ef8c0f0a190cf61bf886703ae) (ReplayFast.packedGroup 6 0x249c3f68007182e030c6c6c2a30ebd2e162d08af70a1a0f841ef8c910f2e128c2eb811104a624ca071c5570aa204440718b849b17196c6c4c1b50c91290e35b8a429b0f1e7c14a87569b0b1e544cc8d27048e249a6c1c4ef0f5217fa6c0cd1d053e001a6bfc0291afb211c35d49e186c224bc4f082b89af7135c2bd8a569af304f42bf85d89aef09dc3ea4c6b877a31aa6bac10301ee0c826b9c0f501b135c611682109adf16b43c94d6d81f20ed26b5c0fd02b1140625385009ad3059c0d44d678b6a0d7c3cc4d6589de1964224493582fa05ec49a4d6385ca0db45714d6185ca0b326afc091059133163898cc49abb064c6a54d5b80262f5468d842a9ab31ae4199877e9aaf048c04a4d558b5a2962398c7310bf5354e32d89ae93b31b9c4ec4d5189fe167c28f4d4f89fe16b450b4d4d80d20b3a6a5c27302fa07526a4c3350af21e026a3c091059d34160e182651a0935161d983af0e921eaa6a1c6f90f29350626584489a7f12a426f4d3d8f82005269dc35f0fa934e627f859f0a4134de27b8a8c9a6b15f452e4d3388de34c638486929a5f13dc3af4d2d89ee148a695c5611a53131c3494d27821604343cb429b84b20a6a692c2e7011226c2691c0890a76268a690c2630385347e16382cf01120bfa121c24f04860e2268ec2a109fa1d7a68dc4a509bd34662ef84a709b9345e1e9893492e30f7c4b88a149a2b01a40c982be9a270f642864d118ae61e02687c4f90ae6143a686c4d90e55342e10f83889a1308341924d07895e18da682c25d0d29340e3ff81a89a03099c1bd4cff8b5a1e5a67ec79713321f7267dc35b12e533e62cf8a64985b1e946164cf7864e33d62b5878099e71bf43e94cf186d20aec08b879699df121c3be4ced808a030a675c31d04ba084a674c36900de0aea2a9c5a10f2e154c1a980bd063d339e3de881493d31e7c4f44ce58b0a1df2671c3bf08b1338603b852099bf1ef440a833699bb03542b4869106492c761b28b1c99b716b45334cd9871e039c1c44cd78902120c52e4cd599a60e2c07480e51055334e07780eb1055334639583850bbd333e37a85a90f25263e2d9898e999b0a241344ccb82aa17e42fd8545190d33260d983730599331e1b38b210f293316106869499871df43af86150a19330626e813b0bbd1fd65dd87f502fd32fe3778728997b16b44eb4cbb8d821a4a65cc3e107b224d265bc57d0f0132d627b8a6499671b2c36480309963067c30582bd00ea001a657c667089d32b620084031251108e1e4842299570c7c1178324849309240b381fa995304840ab4ca58aca15a408184910061109e30086ef0c6e1bbc3c984af084e1e5465281190c021ab439387d30f7e20cc4148619095e0ef424084050b4a136a653c93b193d109e37786010d5a1c9c2138618994b093c4d94ca38ebe0aec15c860b00d601bc4a84ca18246024a64fc4af0a03046449343f78a020fdc2914c9d8cca006c22549398c1224e264dc5af138132663838648992f0e7c4dd4c958b5e1e4a649c4ed0bfd324627c8552991f0a4c3a94c8d82c608640fe4c8b8b0e16145cb4c898aee15e45cb4c87896a13ca60ac01318290fb621a83c907d9321661e89268fbb1f742db4c83879a12f420f4c818bf217fc25c84f298ff20cc26d4c7d8b8216fc01f4c7b80b2144263cc69d0e4d1b761b1884c8db71b6c36e4c778ad61a6c3c74c7387ea147a633c3db085130f660b875e94e7055429d8a72983b180c3af4c0b8dd61e525fec4db17af00a441b4bb18f9a249c41e85b709f224ec5d6c3db0ae214320e9c53b1765022e25484af085901f629b892c8093074c445807d0092022c3d288830afa262a5d0cb871105269e31b87590a3d022e03e888b1126022c3ddc5ab0b521eec3d8884d8dee1e523ddc5a90b560d8c3d8c7d30bb7093413f8a1f07ab1604359877c84ff160c19887808117022c3cb413589b229d45d685dd0b0604d2045c793111601f402481d30ef21ec4449808b06c60d9437a87d3049a2b545d68a1e849b0cbc0b7c6b50efd022e442879706a60d8443f82e90f261b9c377888f0cba192432381bd037e103c209808b001d012603e87791116219c0e988950f5e1eac1bf871f00921eec2ce85ab0b521694443816f110a1e542ed887f11ea0a7415d8b7f164231140348197124e1f4c403827f0a6a0fd412687d900262dd4035842b03020f543dc45db8b4a221c2d485ab0b3a0dfc2ed86f90e06249c3e98803100e09fc61e82e300262dd40ec8635085610b424085d10f021df419786170d75176e154837f111e176c60588568bb70b8c00985db048e09440ec45db8fa61f5c40387ff04fe2e820b7c8951116219c3ca884d10fe23d414e8b7f164205bc62281970bb6215a426c37f10ce2ff444787030afa1e043be832f06622ec4171884c8f771e5c024c71f06fe2254445886706ca0d841b1887f0f7616742d485a50f2230fc3e987d7110e1f6440387ff134e215c1718bd7110a004c13f8b751742076463a80490c02060419782270efd0126009863707ea0fe429a8baf00d20a9405180490ebd09fe13f822318370cbc3bf4bd790ce2ff44478c750afa2f5c2ed4bfd8cb210545018a530a6a1f9e047800e8f77222c56a857d17e901f644b876100f91e1e16e81ab827e0e3a03ec8971116219c0e9889500fa06ac4418b8106ae))) (q (q (ReplayFast.packedGroup 6 0x1a545828761112e2234356889304ba0954106888114360124334874f0eda07b250dc761112e1d8c44689590d5a224c34d88450b3a0bcc44887a31c3926d60d98a0892b31d8444b8aa30ef9211609682f311221a4c34a84bf04be00fa179c679136a221c179888b0b4a1e4c51286e707ea2f3a179c9b5110e286c4498e430cce38943b088970ec622343d184ef0a860bcc71387770bea17f444186e701fa35bc444895902361e540ab835b108926d672189b51c4a286c449853d0a5e14b4208803f023a31c444589838f46260a638ce251c8614f429789b50a5a104401f8123125a223c37c8761112e1d8c446879318e225664ac85689c871d8c446888507be1d845b088969c8306c40f84e37811a034c02b49b58ec2225c3b1888d0d4626d43db888a9c470fd44ba49b59c4a286c4498763111a388c373825b04c2099c387888f1c6e22144da83f507fe221c29c852c9c6f286c44987a31c4a19e43b1866709de150c17985f50eae220c371823d063a2a544404e239436224c3d18e250ec6223471388870a7214b41fa8e371c46223a71bca1b11261d8444b8763111a1a8c3018c031c6b28544424e2595463892719c1bf0c9131ce1b0879a95471d8444b857d1c65286e33c871f1c6e286c26387150e3238d401c8265154619344428415110e31cc2e54e3f84ce1d8444b856b0ae638c444484c10aca38f6092803e9c77289c442495988a2256271bc763111a1d8444b8e371c73109c4474e37943638d432383f5154622144d5888718e628944454aa38ec6223430187611546225a71ac763111a180c3b088970cba2a8c4424e33911615cc63988890b72221a50dc761112e1d8c44686eb12b2114450d8e318ec2225c2b585731c5f15844444bcf912238b444786470cae2f3a716c6f9112138ae514888e927b035c06780d508de11a4238803f0062003c105893d0d2a099c5b88e2984720c720b6c16d03f9389e3b088970ec6223450d86791c4e15ac6398761112e15cc444856108a21d8c4ac888c9c4f31cc44885170ec2225c37586f91126223c32b86471c4a15ac2b988890ac212f41e68475083e13ac2a185f49c4b1d8444b876314362232711c6f9136938863cb83531c3924f62388469019e035c018893d001d3876704888115162e1c43f888305d20b1c12e825707620edc07d893e9c331a544484c738b3a1d8444b8763111a31cc4478427112638643338a6f1109386e2dd803e9c3316744f68c73111e1d8444b8763111a109c44987a31c363864710874d0d363874711803e9c3b16ec70e4e238ec2225c34d85bd1c3938863b088970ec622342138893051a09644418e1f1c122e1c4404e1f95f2224270cc4f70eaa199c70c4e1b89ee13bc70cca17110931ce4f6859d09ee386432b8c72895b1e5c3c9855104a612b45094e198ec2225c4f68763111a224c3568e191122386c70ecdaf1111386e2ce85bb0b7a00fc3cb83531c1222045c38a8b110621fc0df82e9058d38662ce8a5896c3180c5b04caf87fe25d2179c66709de150c61685f505ea0bcc00e8caf089a0f245004e1787fe26d270ac881053a21fa709c49108e938462b4856101ee0362619c05501b10d56441887f10ae220416a83551865383e46d8a9787be2a5a706c6010c31382e50885690ac203dc24d859a82bb056c0ae80f9003602da704c20d1385381e07f83509c0b1044296444b8896113424a83f09c0704a44ae4e01803607d26d1c265007d2d8e048852e93c30a744f0494985aa252238bc67916c51c5638a803d0e2d36063ad8d8088bf117c6d14d9b8c06366a6c5c70f1b1533261728cc8981309746044dd7897a375a6b8c1731ae1328602a8ca09bff112c25b844e93df27bc01f4d5780aa355a6fecc0511e52dfe1b08b7e9bf716842b785d69bf30f2c1f54df7801603626fac53f089d37ce2ce89909be316a44e04ce7844a08840ea433b99ce0cea6f7c20f0d2937b60d782c69bd700240324a4986aa29226f4c06f014937563038dd49bcf1c0c3ca824f1bb92c6658c850c9a4302546904c7398e6191a211ccaf084611326f2c48b090a177a6f1c22104f913362d484cc9bc316ac6efc35f0f2d377630086389bb71ac450f4dd983ea07cc0b8818e9baf0f342104dd582c2186a6e9c0e9071537462bc857712752b9e1ff8ae69b9f1e5c08a85209b9b0cd42c387809b9716141ed850c9aef09c46bb4dc38aa21df42288dc29b930d4c4be4b398dee2ce20b7c33302dd371e35a877f1b8b08843944c2b896630aa4eac35d13590b7600982dd13a9370e34d86929b8327b43a94dbf865a1dfa6dec4a709661c9a6ddc6eb152925261ad89489b7311c42b049218caa24826dbc4510ac136d6111838883cb0b3c0f282c89b67035c1914db18aee1df26d7c5730ef936b62be8a889b57035c2b3426f960207020cac26f032a07626d4c0bb0172014404b4a3394661e4a6d3c44d0846113a6d2c0371002069a6d1c6c907ce368634984c5079d367e14a874e9b3b0d2c4984d9b8d3a1a12690c2cb1a420b226ccc20f0d2d12c62d287930a3e12c4203493d8d1a08ec49e89c2909b09144264d978efa1e043598331143d141e24e81030061141628285069b2b03c406d4d9381e203626c8c70d0b7e13226c7c659082a14dc323852d0e1e31f2088c55119221e5c2568111008a037c12987cd0fae) (ReplayFast.packedGroup 6 0xbcc4488bc3096e1c1c32486690d261a543a783cd091a09740ba822b181211cc01f800f006224f42b28ca502020c7c176c12900ad07a617a88930222195c17988910e0e07a444389e518060bb429c876b18861d8444b81e9110e0bb429c888b05ef15f455a42ed85da07a444382f511260bcc44881110e0e195c5e1841b0cd214bc048808d025221fc0078b7b15450bb608882f51126195c0f4888713ca0bcc44887070c9226a401f8e09037e2204545887e83d30bcc44882f51126044432b8c6317850446176888705e622440f48761112e1d8c446888f149a1b9c4ca83530b4a15f427b86010ebe2974415877d0f020f64088869b064e0c0c4448693110224f418f41e985da0bd4449866905e622443b088970ec6223444587a305ee2214333854309de1ddc2fa85fd01fa2c9c3a687570f4a1c2401f814b084607a400e42f79116223c3b1888d05ee150401f810715861d8444b82ed110e1d8c44683df0d361dcc3b78a5d0ae622223b9c2ed110e223c1ff8763111a0bcc448860112591dbe3b1888d0ec2225c35c86b7111e0bcc448866905da221c5f48a5d0ad6161c2b28a1f127a1f4c440876d86c626b22a0c2ed110e223c179889105ea224c3b1888d0e1229bc56185ad0d3614f65a5888886ab19a417988910ec2225c2b98e31067b11bc44442f7911e0bcc44882f511260bb44438be90f461d8c44682410e1638842d685b50fa60bdc34a869b15850bde44482f311220bd4449870b111e1d8444b8763111a0804561869b0d6e1ae43498a1f08d2037401842ed8cd2223c3b08897067a14f4297852d08220d541768959007d0bb629e82f51126199c334852d082210341aa854105e6224438586950d321b14361847305da220449e8ca506450bb617988910a7a0bd444986670cd214b4208840d06aa150438586990d2a1b0c2398761112e0bb4557856485db19a417a889305e6224429e870b0d2a2c9c34c852d08221034361847305ee1b142978761112e1d8c02a8ca1001e06e40bb819105da30b46df888285ef1db42b2805301e20bdc4c180488edb163c07e810100920bde17b8b368a830bcc44882f511261d8c5828541135600fc106825d04aa22043b7868f0e9e1db43d18772935719a42978761112e2566091877d0ad615cc3d3c56511111dbe3348761112e1a46718877c8a8319a429782f311221d8444b87630a8222321aac6690a7a14b420684110a5e0bcc4488763111a1d8444b869b06aa1a4c34b85418dce1e9401f8091011a21fc007820f15410d5634d86690a7a14b4206841105ea224c33382f311221d8c34886950a822c143b78c2d0eee1e8c4458355007e083412e825511021dce0f6804886ab1d8444b86690a5e0bcc4488091011a003c10783548d2319a429e852d082214bc17988910ec2225c3b1888d0dce1e94348476f8cd214f4296840d082214bc1798891010e020c01f820b001d150617988910d361a543b1888d0ec2225c35c86b70cd214f4296840d082214bc17a88930cce18043b6874d0e9e13ac12a822b08e600c401f80dd019202440468129143e329443f800f063e057c4408bbb14690cf644782f5112619a43d3869b135625643b7876b0ee6150400f833d1bae14d4638874d188312d46204c718ec62234179889105ea224c3b088970dce1e9438486918d2200fc0488123025221fc1928aa1925e220219ec2f3112219a417a88930ec622343008761112e1a4c34b86e70f4a1c24582803f0c6e37741fa81930a6a07c4048833d10cd25664478763111a0bcc44886690c022562535c50d14b713e444449ab911e1d8c44682f3112219a4300853912b314b41fa8dd7125b296c34947a7911e1d8c44687699586221217ac761112e1d8c4468e390ed20bd44438669135624b44ac87a7110926ae3b0889705ea221c29c853d111622142be87a68ed329ac17a88870e3e19a417988910ec2225c4d588850f4e15ac2b98e310ed2222449e85648f4f1d8c44683df0ec22a8444b47698cd20bcc4488761112e15ac2be85731c62222c444846f08d211c463842f58ec2225c3b1888d0e3e19a417988910a2e13dc3d3856b0afa15cc718888b111211bc23484710aca24f4213888f0ed219742a189590c8e0fd4712888305ea148a712c761112e1d8c44686ad0f4e19a42b5857311120bcc4488e310aca24f46df888092b319a47188761112e15cc44482f3112215ac2b2893d110211bc3b1888d0dce1e9471f803f12b22146497887e8ed3159420f84f30ed219346388da3023617ec3b585f68f4f1d8444b876310a10bd63d3877705d20bd443f807310ad38761b0887e9b2701fc0074c718aca13cc3b48647083e14e44d185f7024601546c947698ede1da42fa4a6b8ec2225c3b18e391119256633482f311221d8444b856b0ae638c4444856508e2048c0698ad9001d211602488808f4b1c4c385888f084e224a3b8c12b025a0b22334c9ed05e622443b088970ec622344ac869b0d5a1a4c34a8845112612fc334803f02561e94535887f05921dc417482ed0e9e2f3e115829694d716745358aa395162202535c2f31122256434d8693097e19a401f8127108a1d8444b8aa314d60c7a3d2c2f31122256434d8693097e19a401f812b0ec2225c3b1888d0d5a224c422859d0eda1e941648a1b9106275c43f46698ec60bcc44889590d36)) (q (ReplayFast.packedGroup 6 0x33fc27c89990f2a1e5c443859d0b621dbc01f87710252047c29d853510ae0fd43d182f3112e1d9c6878d111b960814309805f0452249c014843285e71d9444683df154e0bcc26587210bf61e7444947a386a61e5c2ce8cff110e1dbc01f81290a6a0fd444587710a76215c2d88795133213e40d588850f4620d449386f71b5e225c3b2888d07be2a9c28684831a7d1e8e0d58885040a225c3b2888d12e228543b9c05b182d1dbe1a987970b621e54373899909f233fc0d588850482097c49387d70f86209c10288970eca22341ef850d0a2215d45d8874117ce28540be86050c02305c204805b002a10aa3a0c69b0d4e3862102c4f90ae6343c6888dcb0efa08a4075893a835708140d588871b92265c445835319fe222408885ed0c82049401f89a904be1dbc3b387410f0625fc34d85f50bf2132c27780f1112624c44a288908e830d4c3a08e188edf0d4c32b86951122350c44786530c91195e3d186210c92223a320cdf30ac917b6088835319fe22242b5858f0b1a162c52e8031112e1d9c10a87950efa184c4cc87970f0212242da8cd3143e00a43e98433908e1bdc37f86ba840b37241a981ab110e33fc44481110866225c3b387970b3a081434d87a30c421df444786490ad6195c4d4420582220d4c21987970b3a1e543b381ab110e265c445854519fe222410288911a861bac44788930ca613bc324874d135217b432b4205932e222c1a98cff11121a54349825f08e211a401f8129024a15942c780670062015c102800e886706ac443899711160d4c67f88890b1a10cc3a088910d2a097c01f86410cad1d066a18795111e1bac449865909de1e743a6443386a606ac4438cff1112265c445858d0f0610cc44887950f2e1bac2ce88930aca13bc4d080f10bf510ce3c186c11262224c1a981ab110e33fc4448997111616343ca87970dde16744478565024a03c44d485fb086e193a0d5c76f0a6e222c219853f0356215a219c11106a60904133826304be30644478d4311221a5434d87a3111a1d9c4b086c11262224c06e86ef0f321ca439385ab043e2de20d5c76f0a6e0d4c01f812d025214d44fc83f5082a10cc21d888f12fa0d4c6a18891022222543a0888b03561d943d1862d0d2a35c44b9837111261ebc3a641ab86a6350c4488111111a1d9c4db88930d821d343a8879f04d606ac441476f8ee600fc096876e8ee70d4c133826304be30644478d4311221a543b987a386a6350c44886bf0eef25cc449477386a6350c4488111111a1d9c36088930dde26dc3cc83f515e11dc601f8c7d0edf04a4297476b8b7e38123a0c2e105b6220c1ba887e8d230b6c43f4669825a195e09285648c8304b470d45ef866609dc1c445e582aa17f22a0c5550aa2044c67643938cd61d5a17ac2f5028e223c1c9859d0a821e3c36089a11122054c37c83b306a61e6a2a0c5970bca149e14983b887270bd41c989a10f12054c2fd874707710e4e17a878f0b1a165c4448293077219041d885ef0be60d4c21186e712ba14b444385ad0f350bd63b2888d028e223c1a1878d0f1625e444084ed05ea05341ca83a507421d4c37383930a4e21fc16381931bb9149e3b2888d0c020a741b0875f17e2296a1c9c6e70b3a131c6d182c718e621fa17ac343110225e4276878b0f1a1d944468147111e17ec2ff859d0a821d4c37384c70cae0e4c6ee879b0a4e064c17a4657876e19044ab454192f213b43c685ff0bf60d0c440878b0eca2234088888f0c020a3414a839f18fa221c27b85410ee200fc26384bf03d2127c21f86728a8328d443f41478eca22340a3870f0e0e1c34448803f0c0605342a082930e661cf42cb878f0bf60d0c1cf8c7d0ee22204443887f09ee28d22a0c1470e1e1c3401f814d0c821504442865909de1d5c3c58789076a04b42fd4641829a0ee41db878d12f204b459445418eca22341ef81470e1e1c3401f814d0e0e224430186e70c321a6c179878f068625e41c9888109da17ec3ab859d025619043cd82f5859e38720a3c765111a051c32c888505ea1a6c36088910a73180c50a42f58222051c32c88850eca22341ef82f50846196c01087530f1e0a341d2839f0bf617fc2938c7d110e152c27b8c7b0161149e2ce80690a4e299c44344238f12323c2cb42f58e8213b44bc878f05e715ac2c68a6a828f1d9444681e90d3626843c48153028e1b04443889109ee180c17984ef1c690bce32383f50bf6167428f414783d21a6c3238765111a2794601841b110a0f7c0a38b5b112107a63a7874d052613b42cb8bf8828f1b04349874d091a11cc4bc858d0f1d044617a88930222195c17988910e0e19245e1866903d2051c3b587a31116169444389e5083614bc211869b0d2a09740ba803f011b0234007442385ea224c0a387a311161d841aac7b7112d051e17a88930222195c17988910e0e19245e18763111a108c3aa8257028e00fc4f2841306aa221c5588884828f0bd444982f311220444383865708461d3459386c503d219245e18669028e222406485690aca32941e6868f0b1e0404191888b110216944438e37001e06c402441478b5a1684443888b0a72051c2fe44238cd21d8444b84230d361a44179889105ea224c3618b270222195c5e184b70cd20f3423985410aca03240668543807e282c00745418d361d84557889688470bd444981110cae) (ReplayFast.packedGroup 6 0x1c34387803e846f1d543a68237052d1fe63fc87ca9a9706fc5ff85349a7f0eec22d4d1b8856346c2174d318c9206fc4f74d0b896e107a679cb4b09c6132450884468ed316f43b44ced84ae0a62654c6ff19e5319e66b8c6699130b9c4d84c7b8cb6361a1c0c5a50afa1e041c0899498e715cc2aa47498e921cfc11f4c718aca1584067846900612c961a28b2498c717fc65485f4988723bc37788ea985b09e43c34bf78dba2fdc6168c338dea3252616c365049a32243e98d9697ef1b741268797133216c43e989271ba2365a5f8c20b007d2f6e32786490ca6107a5c2c1bd035e19d25c1c341067e00c25a5c65313dd2d0e1a3834500612cae1b682c6961f1e544cc8a12959f08a46da4ac3844a342a55ac2d3053e065c5254ab18e122a8e385803e94e308a466f4a6b8222225252dc4fb09fa2542513c31d063e081c4fdc0cf006126ae32c870d0826192a4c1c2eb14e125a611c818e92b30bac5d1494586b6233a398c9310d291cbe3978730927b0b2c3268e030c9124b60968b2a908309940e04835801600241f8802f031d084634b869304c208423d1c27717ed1e362c785648ee3003423682128ed311a4018858f019215923a0c65f12d1190604782ce8bdb06145b842058bf217ec29b84f283572bdc2b684f90dde2e120a3c12318650166088889506a6016425081ab0eca223410284bf098212f40a388870a6a14b42f6889108de222427c87950f2e16842d8888b0a6e14ec442885707be14342ba86410c9e223c3008703142a258c1138bb08c8301a41a98193058a21fc16d82be8bdb016410284bf097a051c443853500d21304088889506a6350c3ca888f0dd6193c323889303260b1432d887f11ea0afa0a3c059040a12f426081ab0eca22342508111112a0d4c67f888908de22446a187950dfe1e5c4ca888f0dd616d4445864f0c8e224c493879d028e064c32d8883170228dc4338cd51a9624ea102c1ab00b20d4c10285ed1112190426284c30d261584448858d1a86222c4478995083a221a320c2050c82224c50e86e70dd61a4c4484641840a01641a98641111e350c69888908c8306ac320888709ee17b44448765111a01641a9870d16be22141ef87970a1a167458746418bda222410281ab0eca223402c803b06a6170c2b089fb0ad21e344a1831b0d2e22446a187950dd6180c44786e711262d7c32384c9110a1d2c4b18179047d17b6102805906a633fc3ca8797110e1b9c2d08693111622446a186eb111e224c20e84e71b2108160d58765111a016425083530d36081450e86e70bda222467f8797110e16742d085b10a5a132444585370a76139c4428857112625c450a805b0dee2e0a2f6c1ab0f12142e1a9897f0ac108160d587890d361d94446805906a6130c2b0888919fe221c20e84110ed2223a0d5c05906a6225c3cb859d03561a6c3be856b040a22446a1888f0a16107425e88870ac233fc444450b82220d4c3ca82051122350c44781ab0dce191c3108766840b225c0d5869b0efa15ac1a987970b3a0164102843396862222102c89703561a6c6d741ab82220d4c44b87970b3a1e543738059094206ac448869308de12f44448cff0b4216c4443888b0a5a14dc29d88850ece215c27c8daf1a220814687861300be372c114892700521bdc6be41ab82220d4c3ca80591a861bac44788930356222467f888713ca19443b341ab82221d9c08883530f2a1bac4498d43111e1e5c2ce86e700b2194432389e50826106425e84b7110e2b3c2b0874d0bda0e6c3d7405986a610cc34d8059112e1e5437381ab007e1dc412f88930d2a0bce34f889083570bcc088835300b21e5c2d088890b3a1e54373876708661a6c4cb88870b9e06ac09481250a6a15a42b28dd7079a12442cd8475140e040434a8e37001e083c0b988810c5a1954024405988661a6c1798997110e06ac44283530eca22341ef86410a1a14543ca879709f20164373859d1112142c01f8129024a19a471b85350ad212444a183cd08ea195e5ed800e8a170bcc1a98765111a06ac44286410f2e16ac3ca86e707be143428a850b09f613f425184330d36090412f89270d2a1ee4448817b1a86289c433888f1b16224a320c765111a10cc34d82f306a615ac2b688890cd200fc120826704be1d0434a8bbf11221e5437e87970b56249a219c2f3035622141a987b7112e1d9444683df142a2c64300856b0ada1e543cb888f11121b9c2e88669154e26a44ef42f386a6044417988890f4620d444b87670f2a1df4373856b0c82049401f89a904be195c34a8433184120d63d182f31112222c0d588850eca1634446866917ce285401f89a902f2180c300826704be05dc448888f0c821a5434c864f12620f343d2c0cd001d1e8e1798889111606ac44283530d361e8c3b2858d111a19a401f89a904ce097c12c86951122350c513888f1126193c3ce83f50ea6132c55347a38d360bcc444888b06a6225c3ca89990f2e1b9c2ce843311261a7c37b88910d2a097c01f8107024a1efc2b288410bda16da219c11106a61e5c2ce87950dce1d9c1798889111606ac3b88129024a10cc2b285350bda221a3b8c11106a61e543738767007e26a412f86951122350c447876f8ca21922219c039024a15a42b28dd7079a163c503858b0ca211d4018862d0d2a081c6b842f3911604440d5888506a6)))) (q (q (q (ReplayFast.packedGroup 6 0x32b25b2ceb3113110f65b2843c80a301440074b65940228445b28560887b280421e815b1d46167475685bb0b722ae42b38b6b0ce239b45b4c79716d20d8445d8a5911792dae2ce83d107e200fc01681471d062dac7524ead94023a8c2ce843d1d4e10f41e883ef0cbe3ab2772c57d11f13b8e34982610d2d3b6645b892f11453b263c98ec90dde22a454588bc9d9322e454588a496cb28041f88a11005a00bc5b24ec180721c6c32b40d381a6003a736ce6d007d3a9e12c87929cdb06cc16382cf05d63a9a721c8af06b6226221eca011cda10f45588e4308793aee1b089469cf72fc434a4b658ace2d9400482109cdb284462846578192034c32b80309c8728443494c01859e0b1c721800e96ef231452688c6950323cc4888a1711c528be47688fb0a16265221eca8114023a8c1f7843f087a28442b381271cf61e742ff878f145e0e8417a4a81980239ec1f7843d0cb20f442de85bb0b3a00fc38b87a9051a2a0238bc7970a16242438b8e6c96c31e5c5b08b769d0706fc1674e7b87de3486335884496ef23041b088ac96c32ddc1b08b6099e723044888917115a1be44974b6196c222da5bbcb7711452d865b088ba96ef229c5bb8b5a980328047514909916e0d5c464474991820d5c469450b91760d5c466415b8c4a056a12cc2590dde1bac4854259921a1be4489415b9d763b8c12c815b0a16126c2b583d107e6199c32e8761157624220adc62502b51106466869f119d056e75d8ee302b609661e586971d32249418d8569025a3b220adc50b09360fcc21f849502b63b8c1e483cb1d7615ac1e88ec104b2110438a8749058230041b7803f0b861322600c943068a0dec12f852d0ab60c8a3a4c37718020b02220c2c11db214b212ccebb1dc63b04285849b07e6110421f849502b60f241e5856b06a60f4474e8df31c16163c0188e830ad20c5c18d83530e9209641b7803f12fa132212cc35306f6096411f81791d3a1e5430f8be08e930d4c1bb803f12fa33ca160ca5d1cc5056e77183cb1d76142c775894302b60636103869682b73bac75d850b12860d142c9858d09360fcc3358659088210fc24a8ee307920f2c00683d11d82056c1b78ebf007e131c0c6856906361d220adc3451cf63b941bd800d00160de40ad806505820bfc6904e7b86a6097c12c8e7b047d3bb648a890f115628ac4684eeb8a16126c1f986591d763b8c1e583c9092a0d4c1e88df31c1615a42c780d506360c5c01889371cf61d263a4823f1ba21ce4774c4c9007d3a0e3be8e829d8304b47604bdd97ba23a2773ceab0f2914ce65085329dcb30041bd8129025a14ca600c379180214b2771c50b1dc318945004edf9d32081c34a869708de1c6a43dc91510f6243c48c88d10dd31a7c3748a629d77189475d4edd85b2251a76dc58f00613b6609685c3135200fc133864e9daf13dc4794ed591262a244484ed394ba221a768c87f1d5624ba761c03b1d853a4e74988929d9f0124766ce850a193b2e0bb800e9d93131c01f4ec782520494762c057001d0cb619688829ba3099c6e84ec3807a0df2484ce9d12113b0601d8125157215a275fc2931bed3aee1a9897f0a162844500800b1d7615a275eca5d11e524263be89089d7703dc09280d89d5f253c75785609d7300fc25f8daa9d6f245c4568911155621f26fcc48f1bf13ad645c86ef11793a2e47e88f911f6228474588729d673a144598a6510b10b0605982c101753ac64668d4311953abe1e5800e9d5b01247524eab9c5a223a754c03f011e105c0074ea780aa0252752c8bb116e28c445e4ea3942215826fbc79f0ea528be3c7834d01ea37dc1f840f380aa328407980ba9213242448b8a2f123517262e4877e9cf705e473d484b87de0fcc005884a892b10f424a83f2886b10d41e483ee9d4309e44644e9d8b923a744844e9f841205da74ec9170d3a246a74dce710dde39ca74cc26704be1a5274bc7a90ea53a5674a8049116e22e421388bc81e703cc06c4e9580922302749c88f110e22445ab88849d23182431c4e8f89ee23ba746c91b122e21f445689111d171ba4744c60914ed3a1e27b88ec9d0b13dc4594caf920a23a44818caf11b13a067408e83922e350c4884e818f2a39e473fc717112139f648a8d43121d39ee55d87950c3a39e648286f9120539de14b87af0ea539d647985a51201399e73388e89ce723e42d288ea9ce323bc2d288fc9cdf241457c890295772aec4828609120539b657c89108a1718942854e6b9b321c542644e6991e2169447f450b9422142a733c5a511ed399648d8a59122d398e47488ef146223b26d6c88b112e224c6d688909cc3224c4488a311119397e31283f099470d1c0184bcb99461d7c1b38bca9cbb00c472dc46916dd396609481230649025e0918055012d17963d485e49caf045c0524e55833a1bec31c4c938f52324a729c373076d394614a865b03e5393e3a9874d04aa08ac331829693e313bc4f84e4d854a1d7a712c1b11c49392e323864f0caa0702724c2791489391e32a8648974f0b7c5d34e4584c60702721c08105fd38fe04482e7059938e620e8e3786ee38c61bc803e9c4f368c3264e258caa1932710c09106ea0b3a70dc37506e62ffa70cc36d063d380e0db82e50cb624f45704dd184b21d4a6e4cac304e6076a0ebc13903ad36d604785349b231c4c388803e9afb) (ReplayFast.packedGroup 6 0x126c2f08d350ad2250c24a83ed02b60d140c680d50c3a19c438a84c9007e0a0c0f0461d8c4a28441f7849b07e2178469a856901aa250c0c683450b1a0eec1f9843f084a12541f6856b02b60f444f5852d063a08ac0ff8753007e1b9c2508abb1682399c739861d1bba18dc0b08a5d18be14324f5c73513d60c7269ac3ef093618941f885e11c16163c508856900160fcc21f849507da15ac1e88e6501b214b401d811b0bfa34d45ae843c9a6b0b043d48d349ccb0fbc24d86251cca28442f08e0b0b1e00c40c6856b07a23af473f888c9ccb0fbc24d86250bc20fcc21f83ed0a59398e43888eb11da3a2444f4d359d7a3b344c58f0c96e717cc1da4b6181d6287a4f5c1ff1dd1178608885e08e2f2e0c19045e19df227ac0ad83ef0ab617844a18ee11cc6254c38b83c91e3616745b487930dce31324f5c3ef0e2e3be42b583d10c4a0b0238bcef902b60fbc2ad85e112863b8438b8e6312a60a1c2c685930792167424d862507e610fc32c89eb0f3e25e41da83b116e602a42984953868a254a38bc3ef0bc216344a1855b093615ac0ad83d10c4a0fcc3358cab1d9d178677c83ef0b3a15ac2f086251d3a1df473245e39d7a3c445448efa8bc30fbc24d85e10b36040c07e8ef90ab616740ad83d10bc6171431283f30cb20c7c5b087168bc70fbc24d85e11df216741e885e307e6196469a45e387a2194469a45e19df216741f7856b07a216e42f08a5d11da296447745e187de126c2c780311a420a1c2f185e11b813be677089ed12493b8677083ee9cc7170c2e2803e9a4316ec2de803e87df04441f74c51863a09541d8428597060a1401844b9851a0ed21f7c3ef079612e42b041e385ca078c504484b852a0b941d744b987de0f2c25c8a170c4a31442b3884b1e0a167432c8b4096c316747318d2116c2196c4224e638f5216ec1da8ceb851a00fa5b0c673052a0ebc1728b6096e3296444849eb9df21e4a25cc3ef0796189450b83d1097239823c2c9eb0c9d12e61f78e63005e0f2c5b88625092a285c62883c9001a056c793865b19d612e4387864f04ae1e143a944b986861e1425c4f2b91060d6c43f4ceb8f1e1cd4675864e9cc70fbc1e58567019e2dc43128a1718a216741dd815b07a200c41f98215068a109418e81ff007e12842e185bb1e560b04753862f1cc613dc28f840711162efc4124f2b8cb23c9a794c59d14ff29fc3c987970df23c5a793c3ef0796285c7374f2598421e4a788cf1114ba23ba142c1ff05093c8e455835b11a13c8646e890b14de23b20f0c1ff03c208fa25cc03f052e12e278fc22b06392dc63128766897312e4263875294ff23344eb88a6942f31446958ee3007d27ee31d8759142d0fbe1f782e902b627ec5b889fb07de0ba40ad859d14fe123c5134b719d02123c2afce810abe3c541928207041a00c407f800f16e23ae278ec43d0abe0c7a740c56706321a5a5b8c12b00ad27ee1f782e918e2081c2b280d50ac211bc0ad831d129e08e40078b7b16e200fa1f7c9fb07de39be2ce8b419d561e4a4fdc3ef05d22d04312815b07a227ec101831d068a08e47378e8103262512737ce6f1cfe225a740cabb1d021e4431c888e83cf06bc16381e702ed3c6e2ce8ea69d5f1e4431e49fb8ac2159424789fa970b080c4a2831d03262e1419f8dab84b21e5478b8e9117a3229c1ad88cc96830ba47578bd11b56003a1f7c2e902b60fbc5a08cc51e36083c01f80d506493c6e31282e9001e28446d543ef8c4a3c6c32c83ee9e3718941e88e609e3328f40dd803e928b080c0bb41e183c209a2454c94511512d363d48b4c9e2f232c1ad88a48f8f236c4618a2b1139183e58a8a890d3e03bc39486870d12088430787c69e2b083c1924f138df2293274fc8fb1d2b29344764cf3807e06e451e4c63962a243251ece9f007d1dd64668a3d114d19b66cc800e887b1a4c771871a85d310f43b082e88ccf39e476c465d9222246c4698cfb11590bbe0df82c685d3189421e83ef0cce19b432e8e95087a18941f7865d0cce0fc40168a111402056c17782e90dd32a1444042e985d2318a177c43d0c4a0fbc32e866d0cce10fc1f8802d14221254500815b0eea1ba41778c638592051c2b34a859126223c5de887e905f223c4338a7710fd1ba667986e9111e219c441882f10fd1ba643588b9117a22bc37488ba8eeb3b8c6958a8485df1dd41778c629e23246c2be88fc9dcb3b94488443d8c4a10f2787c6ef15293c3652e88c49e17235c47388f913a223ea784c781065b0cb44404f07810a00fa782c89311221bac52087929e0716e42b04be5970e2f943c94f01952a220a41ec6f90c1225d45148793049e12bc08c87cd107a16dc77fc9cf11093bf64588357118534d63c98efb0df224444758d3511f13bee48b88ed1a6a23ea77cc7970a161be47784ef78d3e1ca277ac055001d0bce17988929de7012445a4ef191720d5c4654eef9142169444f4eeb86b622ba695c46f1a550a16142823e9d770a74756c2d91d752fc65f88eac9a5311bc6944ecb916a16944594be597ca233a760ceb30b7a3b042b24eb388de16ec2b04ead8d2a368c76542238e56088c3934b3381ea2cca0f1c1e3075d3a8e47d893911f135b607f8d6c9d430ec41da82f115dd1fe63fc817e9cdb1444076850c9cbf3a8443a443d940210f401d8c51157211a472f4b6b80ea)) (q (ReplayFast.packedGroup 6 0x1b9c3498dd70a6a01a4554887e80f7385447a851710d622640cf894719e20af41b380690abe1b9c38086930f9a11c46eb87e90a62260429a8e7b0b72003c2a68041013201ea2afc0690f26271c31e443f885610b424084de8463188c0ad420980ae198c330854f1102224444780490b9e10fa02bc62100ad07165c18e18835b1a3c191418784b21e5204ac33f04620c7202bc765012a071402b8df31a5210f4238855908d2157c78e405781b2071404a820904d2015c33681ad08d211bc10781870d2a31c4018871b1d3235d202bc0d70776253c2b48edf1d3211a4237803100ae00fa0d6c0d9035909a623883cf0d26131421e420984d208240d642699b32083c0bb846f0d2a099438d420980b20eea0d6c1ad08de368400741ad887a11c40074095838a096478d8a1d0129057e2b28561019e119401840958c4e02540af81c504b21c5406c83ed019e0354018826904120c740bb8327032606b401f84610ac215ac24b84c907ea1e0431e89108413033c01880d5041200fc23085610c4a36b2134c3bb04d119761fa8a8284d3033c018800f08ca15841e7856b07ea3b5448889171506246a04ac15f0cca071406c8189170a32ac06b80d5103e0c9c18c833f046a025400782690cba06cc344426984b221e40d9803f08d633d42b0409584b21c54134868910f20794163803f001e0bac23589f5012921e63ca88a9162a2f4240fccab01aa035c18e81ff0d1200fc007846b0ac215ac76a46899222245c48d88e3007e003c5ab846b13ea23ca2d1c69f15121a242b58db68777035c4a78cab063e15a431281030922166a0afc1c51e3607141dd815f01aa0fb665585a28777096450e415f8c4e057a1d4c6250885057e0e286750c2603640af890f1232247448a887b07520eec2f185a3019e00c41f68a3d032624e21f6c4e108c21584735862507ea10441f645e3867e2c044a243bb8776168c06b80cf001e00c42328561079e18941fa840d07db23fc51288f0877700bc0158cab050a035c49543a986a639f20afc67504b2036450e83ed0b46033c01883bb02be178c01f8a3d19e61e4c120819316023a3447a8dab064e1e0465b87950ad63a2c08c84e9075214dc73185b3103e318c485481f945218e443c88a70eb632c43eb43a98bea0ea42fb45e384b21384230849f1cd618941fa8411111e25d474f43bb84b228742d183bb1389168e652831e87770904212825901ae033c0078031077611e42328561079e15ac31283f5081a178c44783e3103e25d4753879511f6168c47649c59256084c4e243ed84b2287433a871501b228440ff831d046a0fb413444438bf6110c2fc4a1184b2287465580d71256080c0bb83ed83260fb2495c03f1256003a0e2ca11038a1984331859d1616081c62f85bd0b8a24b466e8ed71501337619383ef1a661e043c9856b0dce3a0472e8469068213c473b4c5f9a660fbc01f4b0b93da1a5202bc1290202015a508c1c507de34cc01f80d50aca15a423488970ad61e041938059144d27ae103883d8c4a31c23c6ce99161518962c58eda8c3b14ec2f243ef9d320fba2f0ce29031512e669984b906a63a643ca803f0dce04a43498dd70a6912e61f7803f01aa33743c68cab1cb90fbe3858e0886370dbc25c41c59cde19842f081c50c490ba61fa81930a5a38fc2a641c585d21784330866301b218742b08dd7038a14b429a80890a9907162f086610cc63adc06c82e90c3a15942b08dd7129e14b429a854d0156189c05681c51a8a0c9c3c08ee50afa28420e2c0d506de0c6c0e283ee8c3b18741b68ba50a9a20f4296461d8ad63adc3c08ee706a60c9c18f80f70b3611e41a9856b0f020c9c18e8839063e03542ae80d713d62c0451e84a1111e284444883530ad61e04193831d03ee1be4304897514521e4c345824f0b560f0430e4a1190e623ec55588a093d7003c1e7883d87ea223c4ba88908ec323c47348a6e85d319842f082e90c4b3b9c44788870c4a1e4437c8f208c4b293478542e98bc21984174856108a2375c18085350a5a15340448ee71e2e29fc3c8811917a218243e3897514521a2c34283fd049e059c10e83c983f600dc40242e98bc2198433187af05d20f245a9831f063a03dc2cd802f092e393c13082131602347a174cb530ad63adc7738a7f11221df41a98f170f22046430487c705d21aa451483fd07f2093c30ec54f063a07dc345850908b1178633085cf0a9e2244447843f907a350a1f9cc8f00610fbe0bb803f08d6003a1f6ce2b11210d4611c835087970b3c0348d2c87930d4c77342e992ea3c5c77342c18ad2035c10181ff001e105c0f0c03f01aa15a206cc15b07de187424d862507e6197c2c682c105d20f242c985e1079615a40a3800b01b226042b581e085830fbc30e894302b6178424d856b07a218941f68a1107e6063421f86590a5a0b0230ec5e107de126c2b5862507da1874174800b079615a407b814701b226041e88ed28c3b18941f7849b07da056c2f0856b07a228441f9843f0cb214b47058ebd0b1e00c40c68e9d0ef91256296853b1549056e0ad87611a690a0e52e88ea82b7189450883ef09360fc42f08d350ad2164c00583f3087e0fb42b583d102b614b406c803b050610f416042838c4a0fbc24d85e11a6a056c2c683ed07e610fc296856b07e619ac0f0c3d11d9d056e3128a1107de) (ReplayFast.packedGroup 6 0x19cc212871f021a21dc488803311f23b9473987b70b5216ac3c086b70d7202740ad819905b20b8c452884f10c106665f98795048a093c0ea415b82f6185c28a850d01d628e204ec7d30cda1f52019c59d013a232c16f8032813b13bc04787a913021b9c39c87090e161e5401f8353029a0ed467b85fa811f1b0c06c89448067173c2ce8679084a1c7c2a7837f1b9a356404e8517011e229478b8795133206640198b210b6e1d6c0ad883a83331f743828cf110921d6c0adc715127502766ac8dcd11d616cc2da84f702b624ec43c87f1104a09b41ae838f0f2a050c12881d9013e02742888b911a59056e1f085850505043649c8057054e19cc212871f033221f408688730b5216ac2be84410f6e379c35c89270fa6271c428893b10663302086c10d09de173c300859d0a9e056c4a2827d1bce11042e7859d0a9e0b5c6ac8869128e023c4cc887910e1043627785cf0c02167438f854f02b62514086827d90da1ea44c083a90dce08544a38794821b379c2208dcd1ab2251c3e7893b13322034493827d021a0e3a047c4ef0a6e268c0488ab1011e1b1439f84ce833310fc49c8057033219ca428c5a90b5615f43e98c370f0219b641980e709ba177a0ccc897105a10940cc888a811f14b42978411081a023c3364199833a18042d285a90b5621440cc87d6938f16a42d589271276160c19a8780887f015c3398939087e0a9a0cec19d0e0637724e2c48b0c31260627787a907521b1464743a98062054c1d449458d8611a42c5849e8b470cd46e9878088831adc6778e0c887f225c2a785cf105a251c3ca86e71332180438a8de70b3a251443c8d27022e221c2d18b81087e379c30084410a6e220c4c08a9b0c7526061c7887f039a348c0528856928f180438a8de70f22046431b84af128b21e43ee49398b3a015c15386730ece110c48e892b809222da48ec6c11232081c1a289371b66003c57a8d3307de38f41914919928631c2221c6c10b1a1e74277878f088617d407d85450aca158408d846912f2055a47fc469093d23c62c28a5d09121df20ccc8270331168e3d484ef0a6e168c2fa86c50c49206e014893b106e249c26e8d270bb9056e1e88a7b02b50dae5338d2f09ee0454026851f056600dc656881b05460daa454c7b70afa2b545fa8a710f0111062dc844090f7373469d48798b6a249c40f893a88831ea4277882d088214dc34d8aaf0be921462d58b0c887f251c0cf829f087d207e2c38cd30f0106660028199080a18ea38ac3e10d6e186221fc63b057e147408b843e8d1312ac67145198df237744ba8d43145612bc1ae8119006e1f5c4008827034e0f0c0b4875e878712bc28c83c28ceb1ea40aa89f0854f0a9c448465d86861e3a153c2a7111d189e2a2860f823603c40ab445989de14dc2fa42a780ae2aec2a782a706fe219c37c89751caa2aac63a8793095e350c08c8c9f006e303c40d875f06d6012415285cf195a1f72153c0571452350c12786f90f2625d42578abb0a9e22344338883193e2aac63a8357146e1f6c3f08c0f0ebe0a9c00184590d0a1a2c35382488883153c28b85a30dce11022d1c7a909de14dc2dc8c8f099f18942fa44418f2618dc63a8795095e046421fcb0d0fb910ee02b87668797173c2a6430591721be445d40578eca015a118cf011101078e2c38585143d015e02b889481030204007407b8c1618da02bc05700f608c40f18305084a199421f888100920f2c2dc86210c4e09a421d43cb912e224c44383cb09ee0d8c1b2896d049a1f4c6458d968877133c29a843b0a5d10fe4498e1511ea2a1445c886b11321bbc53b819f167233c43c9860b057a18f428e84af14f10c160f1807b00ae08c433a83050882188431382690cea0f2c1a981e5099e30940e482a9087e1e4a267c08f0122003c5f8846f1a52384221fc88f110a10fc4434441846222c445c88bd0dde188431382690f2a1e4c1a9859d03ca01a457388b3011e02440078e1108de2fc2182c07b150a0c1221fc5b30e290f2e6128794860b015c440430387fe2a3c57341e380ae01ec1818665079610fc33282590f261e5454a8e9306a607941b283630b3a09642a7851712b2023c0488e111bae14b42a685cf03c6244448b88e30fba0ff44ba41e386a60794048808f1daa0c142b58565028e35cc07881e308810c163bf889311220c142d1443f84b2153c46088b1117222f445d8b570d3e1e4c393879509b2135426781190c1e092c3ee43cb8a9e0f2c12c88508797096446088b1117222f445d889916ae1a7c39387930f2a1364267836906ce1f72181c2590cea224c44888810092223c18185370b7219742964303912e221c27b879512ca0c0c58a407b80f62252104c7bf106e10fa03dc05704121afc69986610cc601ec4408689111e0f2c433471587fe1e544e7863d06c60d943068da487971c543738695103e221402c888707fe0f2a40fc1751a091c6e4428a6f110d1c563ca835306ca0d5c4428883110e0ffc4e78be915ce18f4305806903262ebc166806d05ce215a344c88f10ce23d470a8e1d128e21fa2afcd271cad01ee447807b0a2e153c44080490b9e16e469188670abe1b9c34984711bae36d429a80910cdb39ec007455f8f2a157c442462385c6215a2afc36306ca215c00987930fba12a41fe842c80f7157c03d88b88abf23d402485b910a2))) (q (q (ReplayFast.packedGroup 6 0x874342415b911e023c02b8017157607240ad81610a9e1be438a8af882c3023c448415b811e056c00b866b11ba1be44588a291a8624bc0c983531dfa282444e415b911e023c70f843b00ae005c335808f013e2aec33581c90a9e056c0b08963142a089c1174161839219ac0ad854f0f3a0dac4d085650f1e0354193834316860c5c27685fb0bea04c40ab80ab03ca247c0b0877482b7237437c82450ac2114434286a702b509163ce836b13421e3c1a185191185027e55d81c90a9e15ac4a1858d042a091404f89031cf2241465786670f2a3a4431b835305d2242204fc77903921c7c2a7888f05062be43cb89c111ba23ec45d809f187d0a0e0ad83df12c614340b088fb117616a42d58704848b2aec1808245120639e446c890511ee1e54748863715f216a412783f9193e1f6c3f08249145909164478e1f045f056c44881618df21c520adc8dd11ae350c4ba8a290b4a16a42d58a37049e1efc3e98a1f105210141e183d91cd9023e0b0843b002e19ac02b815b011e240c46c822f116e2e1c545879714de2324451835311d2170c2e289b5007d08be36080d9045e0b64016802f11fe1cdc72e422f928615640c6408f845e023c1d488b90d82195a047c66b0752023c3c986e7048a1b0433c8d290f261c0c37389c10f2e1de438f87cf09e2041c49387d11006222c3fa8efd052a37da047c3a9045e1b043ce808f0b7216ec2de878f12f21e5c01f8adb05060d4c0d98d4c85070a0c56b88b3170e23121d4c7930f2e1b9c1a981db164a0ea21f9cb430f1d08be4a185590f261b9c41f415b82c210ec36080170cd6015c0ad891d116e2e1c3c988c90dce1e7c14a84b90f1e37dc1f9856082b71b04335815b045e247445c8657970e1e4c46586e70f3e0a543c78df70d260fce2468978845f19ac117815b0f261b9c1f98db90d8219e42b2856108d211bc32b87cf89e21e5c1a987930e061b9c4e086010ef21c7c4168b87151630fc3e8880311161fd43e788c2905b22c401f8a1512c60a2c1138df71059056e360856b1286163442488f90bae1e4c3cb84cb0dce3afc0ad484987e616344a182150ad619e43bc871f0f261e5c4e086e70e0612e477e882d170e30fc463809f8fa2200c04f482d916a22bc5dc8d791a751cfe1a9835706c2234439f88aa897316344a185910d8212e20b0c0570876005c0b0888c90370b946f68993001d12e675f8d3309e1058633581610b3a12e41178e7289731674117866b09711af646a85a511ad12e635e88851c2e221a117c6c10b1a1e74047878f1a66159407a8031045e24fc39b870b0bf6046c01f4161911e167430085170a9e12e444286bd0f2a18dc6ee8119049e12bc3ee83df12c628540b08227124e303c5df850c8d7b221430086790ef21c7c2598703111616ac4b18a15044e1f343df8927177e1af23fac60112c628541138bbf013d1af63f28847013f18041ef8a150a1a145435e84fd004a134c6f2842f013e01823f8c7bf10520f0a3e7c89d0e7f25e417289e887e71b041f98919068a0a440c1c207030512e6360858d0f3a3acc3c78db90aca108407a85350972051a39ccba111010a0e33588b10f261e5c54586e706a63bf444e82e5052a19ac04787a9076e0ec40a9814d02aa00c4141801f0472139c0f581b3007d023e276808e8e2b28a44ba8d43049e12bc64f83f902321f5c3ed87e10ffe28b40b381a706c2092435382190c351c163ae84fd0fea05840b18ddd0f221c0c18a830d0f9a0384618466d8cda00fa35bc54d0a5919b63858e7a8c2f080434a44cf85e205541dc4443801e020c297443f81ae003a176c3bb05da00fa1f9c4711a660fbc0f043a9805a39720c1c23f1b66060c007436b819e159200bc01711290a9e106803e84fb0d7443d41d589ba175a0cec193058d00ce6928880802f223c0198057054e19cc0ce86c101b20dac00b81d504f90b665a186c10f1e1cd45138d3316ba1e3448e86691cf611c475c800e84fb1e5c1a9827d12f2289c495427d86a6076c48440178d8203641b584250e3e075400b88730c021e4c4e087970e060d4c16c857b0afe206c024821510d600c41a38a26802f075436080d906d6109400b87930e0609f200bc7930e06005a1b5c6c108d213ac2c8849e84fb1e5c1a989c10c021b0438f827d05b215ac441879f17f10b662ec85d71a4e1f4c41984dd07c2121430c427d918e25e45138ef2802f1e5c1a989c10d8210945c3835f1116005c13e846909d6127a13ec88103b7289c5928ca2802f1f4c3e082df0ad6250c2ec8a6d042a0e1400b8b0d02f6076a0eac6c10b1a1e7427784430f1e023c2de85bb12f22a8c3a9869504aa08d414b419d80ae22340198057054e19cc212871f033a21f40ea887315aa11043db8de713821ae440d41d58c02075443684ef011e1e4c37387010e0626043cb85b906d621c20eac7930e021c0c6ac81d50f2d09160168e5a833b00cc0ce8245112e1104454888a848b00cc122419d806609f42dc824503390a0e59383f2833b067430089c10f2e0dac443427d80ae0a9c3398033048a13bc04787930dce26044414245848a20b444b4245833a27043cb889703ab110443d403380ae0a9c33981d50065056e1a9815b1de107562ce84430b3a0164024888102b72c9448c410d827e37942ef84811c1902765928942806724e42ce8057054e) (ReplayFast.packedGroup 6 0x284248fc91f11291a463488856973b2bbc1d74b5185e22d425ccc4870902175a5c8c89111262c5444b4b85916222dc70b88b2966b0a3c59a4a5f8996297a5b5c1371aed2d9e14881f504761d420efc28f075e077c11f4a9d82922a725aec1b51c8d2d5e2078444967f06d43254b0d9aae0b3a585c7131b112bb651f83cd14812b9e389869895bb00e42004a0b941600fa562c22b0425234e469835b11592abe26184c70c8d2a8e1ad8c0a88031004192425b84b6095c3244a8f84ba09843244a858efa225a540c2070d8a1a5253dc6450ea129e6101832294df29044d4895d0c910bb6080815b05d91c66133871894c723a47338c60948319346d18646947f130425e8646947b1924262864c8ce319c446d4a398c121a1a513c297045608d418e4a25840e32cc34b43bb89ee227a0f0c1e101aa0eec78a800e83c300e401d81e093270a341b98992942f12743704a11851606cc0f9415b82b60c8a504c7570e9a096c14b49f5918e275c45046a391221a8c44649f185762aa477549e78ad2384c2b249c785a6219a436c86d112527160c4862c832308e40c845618a5a375c2b049bd8112279a4c9c3b7076203ec0ac4981805a00ac370495398d6101a200ccab042501ee200807a870b0e142ee48bf826e17721c2c799070a1caa213c427111d078623881e0880713dc28f84031af622fc6b387a38fa61e8c50f49518f2e1e4c1a986e716f5251e03b8b6a928b07d40f88257038d24fe3aa8939958a1d3a27ac49909e924de147818911a124ae1f48030923b15142778b3e923313ac4de4915849a365a17ac7a105e9243e27c8c7291ff1bf45cc42ed81ae0bb2122c2890489125620d849491c30dbc62840f3824603ca211c7a90845068630681a0875316f41d448dd8c1239520f4c7a903d11a260df8bfe813f1e7c04f447b88f61a223b8c03d0ee1235e23d8ce28237046c6ca4507847a141a468c2f11c011bce2ea838e8723087c11383910baa1cb20d0c6f3034218e2121c6f3048618e245fc35d0e061e6237dc6fb034a3a42455c6bf1a6522a61fa8d4090fb3a3c47788651ce22e72249c4930dbd21ee3ab8b4509e10b5614e82d5147d21e61fa84cb088921de2be8f0890e7127424b875690db223434e889090d3219c531888290c3012445c485191da301447d4849972e1e52213c893112e109c446483f8dde246a416c6ef120d200e24e86e48feb309439547f1891a13ca3e8c8f7149e23a23e7c171001d1dd648487948ec3002c049473f8222005a38ac6f911d919c637c88dc8ccf162c23085608caf03d401844b9890e271221dc88d0c02223a1d4ccb30d1a163c064856285b318245b3411f823e04a405c42b5851e0eba134c63b056a1d7a0edc1530bf5060e17883b681b311c450b40578106003a00bc057111a223c00b843b01b2060c0ed8057002e19c4337843b01b21a6c0e4893101ba18044498c2504d2222c30d872917a626cc10f83a884d310942e786010c3638343948727136e0f8410f84a517f9060e34d854f0ad6250c2c686cf111e0964449888b11222c6451b8d9b0e5226dc7538d43199e338c42687e1193d036600b80d90306076e12c88930cce22420c1c01701b2015c55d843b0cde109433885910b1a223c12c81c903060b64449418384b22d0c25c889281b3223c06c8057002e19bc0c1826900ae005c3378671039210ec06c818303b6180421289790f1e1e8432b88930dde0b664db82d91365195e6958979144e0dc438a41db83b609a6234865711fd076e0ed87b304d21e3a0edc1db04d32d0c13441db83b609a644986ef0461076e1348ec11a56076a38ac97903b71e3401f41838c0210ec02b80170cde109433881c90b22250c2c681db12f2224c37789b3136e060c16cc2d90f25060e10389370305076e300858d03b6224c37789b3136e1ce416cc4af111622042d586dd125e1fc416c4183851e060a382c25d02ea071a35bc12b0b95199e6cd8a5908a2290232bc4e10879156652788868a331d7428744b980b22244576831c8797083419143a99baa1fe2100c201007d0dae56e888083b7250c36785911dbe076a18cce670f250c5e23c8a2685d329f448d42d98f2a1d7c12781691b490b0668e895085072c140f5425f841e05da122c34306de3a8418f422f89fa01820f3c79f0f1e0ee40a789a082c32eec72687b482bf04b45d5415b84be0c7a04fc6d906921e3a047cb8306de0ed200bc08f013e245448780170b3a2be200bc0170cd610ec047809f02b62454487815f117e1be454a8d43125e23441a9873f115600b41728565028e0b220afc0170cd610ec047809f02b62454487815f15f2056c48a890f1cd215942b08dd71a860d4c0b08f230f3e0d0c14a8ea082c3256435b415f8876253c04f808f002e1e741b589a10aca1e3c18c831706860d140af800f03ce3bb20adc91511c2243c2c889430b1a350c1a987610e7e22fc0ad855b0b8617144a9803e82b716445a18943052216341a9815b1e461e7c75083ec82b72564655831d0a9a1574160852c813f023c737808f0876005c3358057013e056c0b0890511b239e44818abb0a9e28a44ba8caf139e2be46a18ed90326093c1fa84af06a60464484852d1c7e0f2c3ee41618602241446c8e7912062aec2a78a2912ea2be46a1824f095e0fe464f87db0fc2158451684510492)) (q (ReplayFast.packedGroup 6 0x82e1058ae6819b1b2c31280cd001e36e4690847115ce188454740cd8d96189406b8cb3019a159475985670b3a16e42de868d007e18845208e3307ea318444f8a8b1165035e06b859d0f2e32cc0678353133a26fc363889681af32cc06780d71a3e040c2b240d79966033c4bd86cb0d8e20d406b800f0a0e0bb206bc83508de15a407b80d70062117c00749ef89ee25b208dc3e516ad03660aa85450bed027601f871113dd01561b6894f103a0d0c47083b107662ccc14c822b006226c46f68055001e084c08d86cd013a03626a5ce251c95026e639809a89d7022427542c59c360dd43268cef058a352a6dac12d14dd36ce20d86469b5b1bdc1114dab8d6a32fa6d0c8f711f61a7447e4d97912638ec4464d9583621d026c4c59512f135d61468df69ae700ec01c871c9ad7309c446480f81ee0c7a23dc26504ae1d3a0fdc4ab03f6201440780370b6211ea691c1550f520ee24c9c0391325127624e85071a4533b61d78f1f19da0b1a293c5970692149a6acc28d1ca535462a285fe9a9b18343af81690c7517b62f686469a8b1e843c74d418b4a221a69dc5a114b11cde26385ca8e6b1cdc39a85ff024217d265ec6010c0e06a25b4c5ef1b9a2da2631c03b18c51a5e441887f197a221a260c69509821a5a5a7c711169d34d6096803e9a570b944d84d0986ee34220e5c6b1039534a61a98ae286f70c8c18e812506f5348e18f809501ee00c24a7c34306391ec62d587b0906b36e44a7800e85d30ba4488405380a620d268bc4f91a1e14346e5805f00b6345a68fc20f064533e64508a8b1169076e3d481da9043106c29685bf0a6220842964cf78ca633be5578a4099cb16845454ce386e20c72670c5350a5e10542a64abd825a2af266ec48d0d251b0e36184ed0e99330e5c18371076933060aa854516a132c60db865b193132be2fd85f909de152a652cc7d0a69328e3d089790765323e2098b5e853308ac14c4c8b91660a7444f4a0f9516146c55449838a8a006c507415d80362ecc04489830242057263acbbb07c606dc490895d02520b2a639c79304a61e5a4c6c2f1131931c66b7889e98d718044af4c63807a0dea5ccc58516db1aa43be4b6997f224ea584cb990a192c1e159894695cb270438084af0c79147e27f85ad01c6147c1e0845a947b128c0a085d8941f13bc335844c933f0a543358ae4927300ac1038730921f14dc4cf4543927e283c11b4083810e020c2a1484191a2096c3878938904314ac0958a408fcb14b45578a41025614c2340c05f0a1d19062d08a748bdb210432643e39242106c0db8655147a2eec320800f15b217b4502402989f234443be850d045203ac24487bd00521f9441088470d020184001804719860f8a340c4f90a1a12241ef86bb00c2011c022875f0d02243a53dc5ad14f9283e278802f052d129619584a4941326ac01f49ff961225224f3c4f711cd250e191831d024a3402495cb6d1c8523962768a0891a3096c4ff48359956381c18f47cf917a22dc4db88b88f3722d44588a7511791cee3578dda8e3306dc3a0466987f20ff44944547877a10120e5c9610e52375410f81cb0ff113ae5d982cb059217042df89a8889318443af4239879a08b651f847483bf1efc41484f714ce147c55b8003080d077649b892a80ff006c17888a903ba14fc2a2807e83bb047c01f407f845a006c17888a9007e052403f828f11a208e41dc407f80fe006c17888a9007e08b458383530ece1e5c47289430cd101fe49b8211003608ec0c182f1115200fc1b8812d024a003c0ee807f00620fa43168cb313ce077a21bc371007d08464d7892106ea25720eec22d003608ec1a9818305e222a41be8149025202c4007806300621d941a783b903ba18a472386e70e32084423488e50f3508b60c1801b05e222a41cd839d141e07cc468803f023e04a41b8812d024a151c2a2853f016235c43d5822d0eca063a11dc40f07ca1122116c02f00560624032800b106a1124322873108ea15a40efc8e516d1060e00d82f111520a5472888d1007e05240c1802b047608b411c818903be0ee408f81290162019441a84eb0c8a10dc5b344eb88921cec5af418380360a541788e5111a206c42758149141e22a4018818f00fe1f3c20783e5089229ec0c183b9025203fc0584a7b8e76392a03fc2f100c601fa275c02d005e13ac0c783e910a629ec224417185e2006c0b881f2915306d414481f289c3104c27084488b3f15b42cf88a8960700f401c828903e626a41d7407f80fe05245814c5f95c606dc49e48a994ba35442eb83d1115112ee25d84c70bf931462978087007d215627f8cf88d8b1b1442a874e989f335c393848b8912122c52e4c318d521aac3e54ac99b7a2b243934bf98d6633920cdc2790336313c1c741838292060a20fc3cd083d1b5636a8750922b194432341e3921a383c48141c7849a078c48a41c182ea07020b8c8d102e2071a5f9c22d04251a8613b86a10e512fc6394872719ae35da5ddc1b71c8d2ee64428a971119169e2d38ce0975f1f640bf482b9aee24ec1948388894b0ca449d409b8afa2b544158c6114ce175c2ec84a50135251e27b875f0c1a31844a38a6681f70ec41db8b83047a03ec1a7409b8212026c0a043fb89b20fec5228b6b0bb92cfe32f8b3e91bf237c50a8906975735ac1da40178cb2005a5d0c2eb0036) (ReplayFast.packedGroup 6 0x3742289c5410a2513362c78625144a081c2ae846f099a0c924a4c01f1669250e662803e8f97181c6c646ed89a21bb463c47bd8f7a1f2c3f68007077e15023fdc089059e06fc3fd803e90f30bbc78382c88ff714ec5b140a781ce03ac05347878d522f6a325c4e907d2113a31dcaad10e1134e52e83d10bae21e463044cd9a1238c2136c26d0d29098e18e894306f6098c32443ed9c6e0c72038c07100da24a21dec2750d6a29121acc7070d290c5e3758d9a85bb197c50642bf917e1f4c6548c9484e7197c4d7426d951e2f3c3a840938d62186a037c4150ca619342f6817500de09cc03e85351942024c094826c84e7194c32685ed02ea2abc67b8db50b82049c136c049064a2202037c9e30a7e01ba0ecc9e30a7e1054037cc470ca6021c29684c71c4d005e00b888f0222225443f8883138e219c4418f2b10fe067c42b8edd0eb6275c31d82bf0b3a0fd403480730a6a221a00bc0170d2e220c08881d91126219c00b885710fe271c7958c8f156a01bc37386f70dea222c3cb88bf0b3a00dc3fd826d110a004c16e8dc914d206040c986130cee1922136c415121e345432741d9802e215c43f8883138e219c647806f0dce220c795871f0a2e26643cb88bf180622140098dc903b2064c12889df04110766009888303b209b40eb8bb080df2b2c4414017822221fc44189c710ce2224037887f10ae01cc64786e711063cac4a48ab5057e1d6c3ae82a1032609444b68ad30a46249c3e983f50f72192c1de83f7110a005c3298893111a09e430c8cd90e7501be433887f1106271c4448c8f0dce3cac42b888700b22ad418b8359111630b43c3889304e6300c037888486b316e44d1806919420aec1f68e1480df004c09f8787014a029c1c584cd04da01ac03780eb18190c5e4338111112a220c02c888710fe271c64786e71e5618bc42b84d30cf22d8444280131b920c5c4498359027e1e1c05284cd04da01bc50943599112221c373887f111616e4574869513d6385439c8b2119d212cc3ee43179106222413c8c2d0dea1bdc5d38cd906b21f743e98327143e0c5c39c4b61980614dc4498c2d1115134e44386e70c5e21fc4e388671122308437f86fd1806221400987971b92157c65487bf0fba20a409f8c49014e0e2c2698b60991f3cac3ca4c818ae6345a3b3c1110ecd29ce0448a7313c60082014c5730051313e13587529813160c3c04b638b822d8a54fc0eb153d0ac6158875e97cb1ea414a839297b71aac57c8d43194e25d21c9c4ef07251cf60a687a90e7a13b46614bad9afa191c20e8ae69713139401f45098a12116a52aca551b661f9c5c44b998cb606dc3254b898c9606fc6524b578e1a323a599c74f168a1c72224c29f08912b461758ad0961714c4296808719dd13c624b84f095cf362c01f4083883610740414add9afa1d42568c089130d27062da8dce937f0a4c018499d853a30724bdc41d0a59255e4e087011a0d24f649e82c689d714ec27541459a4e0512460c70719321b1460448bf8b62377a346c78b0d1921262c1878101ce177a41fc1550f522632275c2e709d51eee08a87968f5b0d4c1f1435986b204cc1c747858b5622fa1fdc4d90b4a263c63083850bba0fec37b81370fa61cea3b4c5731e1118ce3ad8633057912e625c8b888ec71364523872d1b7a091c3e9468f8d6205f45f3468d852a13bc335899f0eae1b0436886d913421b8c0ed8153098e057c4ab83b48c43161c34045659b9a2e6450f827d0ac332a43ca452b86be2b42240c6f706ba1e5222fc59d0a561e1221cc5ab1a4e1762108c65504222b821d4c0eb0a2900a60148d0e82bb0bac29f815c85a7240426c891a83370b4c0cd41cb804e072a068c06515b9032e3838b6e801f032c007406581a2003a031c063001d0106020800e8017002c03240db8016036a004c00901b5024e0048092860706140f581ed0cca007a176c4f91759093627c857109021432105c79317ca3ad2102c1531901035e41f8794813b2c2c04e40cd8d8e1afc06680d71126223c44b888b03772204079c7bb14f9033607980cd0d8e1afc06b8cb301ba1a6c10581bb11e623ac45986ef0f2636f45fc824d109106ee34d86bf0d8e32cc06e80d7019a03cc0dd820b0b9e13dc4b682ed1172244436e8bf9049a0812176c4f712da1bbc4b98a7d189e1c9c3948119049e1f4c3eb8833143e1ffc26d827506060ffc6a681a68417246c48688bd11de2fa43bf832f0efa1db42c28205840a287a0ddc6bf0376224a102cb9715a21f4a079c6cb0c4a32cc78185b901e6159423887a4837706ec066888e83771b1c06b8cb301ba1a6c0dd88c10dde1e4c3bf8bf90e5218f43ca8221109a329a0ddc6ef0f2a1a6c35f86c70a9e173c0dd8cb301ba0d8c377879317f20934653863c837720fc39387931b7a18f43ca86dd06ca1f743e98cd707fe31fa0bbc32d0efd03ce3b180cd0d96189406b8cb30d921b1c35f869b1e0616e475987690d1e159401f80f1040a1eb40bb85b90aca00340dc8ca10a76158429685f7099610e407982f1112a224c70a81bb11721bbc39341bb90fe219c756888e837314bc29a8537084105de0dc862902ed0336066820b08de1a34176803f0376188432442ed84161b2c3b4420b819a0024365862501ae3c0c10582ed0d3230241d4803b0b7638421d4c00d17b50bb638883a9007d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4439c859d1766312405c84ef123a00fc227840b0cce22ac1f841e1836e0b7435b829b15c5014e48f82d116f6020402980b6819b1b9c48f8b8111060b8442b80f10c4a221c3ca8793152a35bc1a9859d110222240f0803f156211bc21380cd099a366441a40f191060b8442b8b81123e03c425e862583a631f40d98d8481e303c4444888b11222bec44744bd81e23aac31240f19122225c44780f1097918964438d6f111112f644982f305b103c64488883112e0b8442b888f1702247c1688eab1392221c72280f113a22212078c73f0036247427785451b4e113c2dd84bd098a0f445b386250ac617dc078803107d21a8c706888c9c8b221c1c0888a939302244e48974884314d425b89f90841361604482eb05950b0e02b8d8482230444161491f8222247a44ac111112933860888ce0995f04446574b4d82222d32600c11118011526088854885ff044417f47b382221eca17dc11105f50be608882f885fb044417e47ab82221eaa3d7c1110f5d152e088854a8a9b04442a6466f822219ba33bc1110ced19ce08886729c733324024441f883e191a707c66b003615146d349b99c2a26e444645e18bc218b21d2c3a50d2936160318ec497e71434287805f19711ec62d487b08c8315b4320417382e62fca5f5c56d118d23d60e08e4506411a2601d803911e90f5e64d8dd2800b069c0b3800514590b0e0e482ff033a28a2057c089176614d420d8e3917460b3c56c80af058601943444387808e383a10bc3571b0a0e1c3f5893b042e0f5a000c999053a012c0008bea9ad318142044ca783fa329a69ec411007d18ce3198522986b0d4c5704b7996f230d266ecd69194d2d3e0db8b4f17262b82636c6390c7a182c2024c2d844609ea60dc24f10312f2e3498c410ea1135e26b8c6c955f01ac5e549ad81d6143a421c3671359039e11488111066210c19b802501d6039c35d851507be2aba021c0430f712ca63558c1a9557349c1c7494d86a6256246ec7d31a7a08222f4c74f0bd21d4222fce83037e117a43cc2e710f11dc63d48b291a4112d614a84b48e9713bc330874c8e8f237430489571556350c57c811910310e96231869283b71ea40ed89790b2a13b436b85fb074a1d4a0edc7a903b61d2c4d0874716251d2e27687a903d234843a58b7283b71ea4211878f03b62682231c20d040e30b401f84630ee22532651c49919b929a63d0897919460ec40a98a689c971e843c785fb02a624c221bc36f086d390e0cf8ae50fb939062ce807c9813029c6044e3f8dba1f4c0e34e3d95de212a71dcc7d03a538de14a8d229593375414f82b8857730ac564407780ee0aec08c8a669c63144473680609c5725b447887d481630bc403180b09c5335f43b74aed8ca6105404887e707ca2bb41e74e27830a19547204e258e0e1d425fac4390946206251ec43914792b5656a85d70efa1e045fa848514e138763f580c29c3714dc70d4ce78d6a339c3bf4bd985c62f6270dc4150cb2294c41087e70a6133a66748cfc9c2f00dc406445388a615c42a84b4985e22d22709c295099d065e5bf819700951d161d78745076525865678ac312c12db62c08b6c9c2322fc64d87d2883f28fc20f4dab84ee36aa707c0430575239601788e4979f1a545e787528173052c04280b89c1700fc27385bf0c39381e00580569c03365c44840c3808a037c0614df386622e5a519c3f51465377e3738d6e9bb7019418f4dd3917e31cc49347b580b61ed2499cca9143d09762548932838309740e0493f852a196c49f86469b9f30946b740b3816603c476246b783e208cc0f9412196fa1adc2e581210171372637a89269b6f0dc45584db5879a36d22f0c8390bc136d620b843c9a8b1ffc0d34d2192f2351268cc6d70f1d047608e82c89a2f1a7446442c385863b1268ac3f5122931fe3e98c7e9a0f09e44334cf793ca35f4719803e96d722446aa889288fb272c5b58a4485b30b643778dbd0f250b6652c8cf712e6046449386ef05b228e43bf877d01de086c23e893a99ef1bbc4268ef6985f1bbc4268728939b00f41728b93139923d601f83790801225647a8894938f271c4754541978223b2113c3df12c6186411387f889672e0c1d844458ea6374414b42998cd6111204ec65f0139013e0aa853f0a82360a025c29d125e2a2c1b08aa9198e33c42598beb006e013c02588050ebe2b7c18a821b185d095612a829899df20a42034a3d98e62b5451e4c8b95a6322c6784ca7861a0c54070810e994b334c53845e589f215b4287454189de17942a08c7c99330b9463a4c958cbe105429f8b0a990b16fc0e949bd85d626f2159ca6700ea27bc3cb8c7305663212624cd41111530b6107820700ca031c233803097b700e401d83ed06f52ec63358d9e96c305246c98b50927f24fc25b875492d324bc7778792874f0e9c0f981f5036225a255fc56d157d286650c877e968f139c5a385f495d301a4487468d8d1a2f924a6c00f00611b161ef842e896b198c4dd43598d7e0d62246c7070d821a54349874f0e9a1b1412a84b5091a0a5c01f897900621e3c07b894d11812b2e0488d90956b213413d4aaf9a321762556c14d0be62ac474b4a69851e00c24f5c6f90d09278e05880b50a8a00824efc1551a461cbe2738b450eaa2d1c283872e938f180447449a38cb6367a2a0c28d0f52055469183b70a0e) (ReplayFast.packedGroup 6 0x13ec27b84fd095e16ac20249d38d2214fc44a801b123e0b4433281dd193a37fc1fa803f0512274c0f94a019bd6381a272c2d1112a247c348801b0cca2c0c44983b902e21eac64a86c7110e293c448403d8cd60a5401e84e515ba05c2223c54502aa006c64a81b1081e2d846d440d98f42165c2ff400b8a8a006c06c844d088e0404332800b14011f8e3cf82951b0e1b5c4d089791691169e34888950b9e014c1bf8099112604244428a59112213dc3778c2b0dee1f8c08385a7013a22924a9c0cf0acd1f8e6308a6709ee077c3eb80750fc6209c4a98e30821335ec2d284d918aa272c4c78a6702122e2c6d6814092cf13fc6b78c73138212c461589669697223c4498b3b989229f2580c437063d2b8e5ca8cda944b15a471742ef85de28920dfc535059e06fc63e4ad7887e1e9a14bc4ef0ea61d3411a866b052d02a63ce84ef1ba22b5c1c9875304ca02a256bc79d09de37441458257015313bc3ce82cf058e0bfc0548d508247048c1674ac5807e35f46264ab5807a139c38687530e9a08d432d8296846700f401d870d0ca22d2c48a8bbb0ea210641198296952736340b04a0788360f3a119ca07046618b2547c65119ed28b62b1858b006128966af803e941306dc6b0446188c238ba25ac7a9096927f614682610ea521062b1858b137e1ea45a28757086e2dca39ec0d50b721e9a2f9c4e70b1e17ea1bdc841007d08ae115828706f507a63d083430f1e165c14981e90eae2d1439e85f313f70c6c01f49bb89de2a4a4d2c6630f520a540a689bb19850f361e68c5881eb163471787a701ea051c4d28535079a375c20e847493bf02f43d349a797da1e9a116c0f10f4e1244116470f807e282c54789a68807100c3878a028cf71d7c33d87928163053c05849d181a2100420d8123024e14d24e4c80f0f4d26d63318b330e9e099c59d43c984960f224d4c5930bc5269e21f8324932f114471748e186da0c7459588e107622c0456249758b3a338249ec7950dfe156a2f1c5910061156e6f08999124d05ce01c817308c50a163cf83430cba253c18f85930b222c1406a855b00620a142f18293007e10fc1d883b5082e05640548534926f1e7c14a82451665247649387e10c06255451683c112e922ae05780891d06203a444cd8b06ee06fc43cc2ff058d15866f085609083035418f465d8f3e1972387c80f0e1e38ca41ec79f06861eec63d878f0e1a13c241ac54d0a59203e2dd8527007d1eee3cf89a28aff15fc3404137827a04dc3ea40c1861a0c5425280c08f4b0c9c18840c18182249a3b5c865027e23f239fc8cf1a2e2332380c8ed0d3a23a22cfcc950036167c4434405880a209441487b903421efa371c56d14c11ade2b984f91b851a8e57a8dda8d3f01d43dc468d8d2220fc44a4667832618e22f6c9a91c51129e0de893c849b129c66b824d0fb9121639484850e550b7616e803e8b9b05442c585f6874f16d43dd8ad6850316941d341cb956a0a02011c0230395171e20d8db48137169404d452586da14921d2cdef07490b6634f82d8889f2d7422745c5805628922a7c54f0b9916662a785988013153c00440db8a9e036a23bc54f08ed11ce2a784728b87153c2e345678ace2222069c0d3111110fe21f88888b7b1e94444446b88d622222c9c593111115762ae888881930324444455b8ab62222067c0cf1111035606a888888cb119444445918b2222222ddc5c5111116e62de88888b1f16ec444458d8b7222222c5c58f111115a62c688888ac7162c44445278b862222230c461111111c6238888888d311a44444403801a106c2f643a78dde100a1d1c3a3074d14961738cec80ff197c03f44d3807a2102266c32f1be512f61808ec888df1ea44ef4205805a0812081c103101d114e27c845285c70b8c4fe446399c62f6a227cbbb1a95112e3d0852683bb19940ee41838cbe060a1b9c3731369102e5c988788237194c08d43f18f421a321c0c665126d08ee329823a85bb14dc3b5420f841e118a166c3e5193907866be8d5282bb006c32f81e08243158c44440539702247c168888305c2215c16e88871892057409082cd110a006c1c08053111d0e0632f81e114222822166c2dd110e057416642dd923e2e0444182e110ae01644ac42cd9116247c168851718920b344478b81123e0b446948796859b2b5c03489970599057628b8c491702247c0c981b7111e057444283ff13f505765c0891f036e223c44182e110ae145c624805380a629f44494121923e0b8442b808505a20b3448f83790e7103c62b4888881730ffc4d385250e021c0c5c64053923e2e043358ba10036223c168805301e2048405c84ef123a1e7401f84c509861d345d48b670bea1b04371412185a2247c5c08053111e03c400d866b111605746a0888702421d944468f13112206ac63084d311120fd42b58db9089503c629f85451892387c29f88870a8a222c624891f170219ac5d082d101e21d9444681ab1112299c03486c11a6600fc14dc379059103c629f854518921ce2029c883112e014c2a2853f1c89014e441891f00a6220414d873906ae22242ce8cff14a2221c0e9888a80a7220c44b8b81123e014c445815d019b0e04443405381e2247c5c0866b1742006c1688625017213bc48e80cd110e00fc5b3840b0986014c1a98cff107a222214dc0f1123e2e043358ba10036)) (q (ReplayFast.packedGroup 6 0x14ec2c680bb0bee38bc2348c8685ef27bc5698926817705542a28b371982325450080bb09c6109a110c89503ba247c16882950442348c44582cd196e225a166c05913d1088643f891f0442222c166889712f20d0c44083610f2e16742d0859113be2b7a166c221196e222a155c79314be175a110c91f00b21a3203fc1dd112a247c168869b00fe0a5410d88970442222c5758d228443225448f81dd00fe086c17b8896843f186430f8607044a1fe210dc29513421e7c23741dd8d2229aa0b8c5bf12f5042e6658e2e816b053c2c9810480ff026403f888d0d3621fc48f837f112a0b4444980b50216225c2138c95110e05c44458c49150e1e5c2c18581055e0d9c1b48b790a421dfc11287590c3505c664a801b02aa15146608da9023e04ac0b88507056a200a0b8c65f0bf217dc1d184e9056a1b92085c0b500fe2254449891f021622446b58171111605542a287a104361b7c24c80d882e3109444a887f0b9e302c52c82ab18923254202888e821702d444a807f111a247c16889310d9a36740a782051116042c0b88593020a22020b8c89510fe24bc4ee8c25192a221a085c1ab111e197c2cf4105819e347c082806308e2159a05ac2d1123e22540e4887f00fe026444681711116224c44280b50d36291c6108d9d0216136458f87970ec61f0400a86c482e302d444288951126247c16881550f42086c0ee817118421b34102c05914d107762cb87a101b2081424c803082e3225403f888d0d36072448f837f0a76221c1ef84f714ba187c73687270e52087c241884d0f9102d643f889500fe224c446869b0392247c1bf8897016a2a1c2c38a38816b221444988950dee225c03f888d0d36072448f837f0efa1dfc07780b50e5a1a6c44a887f1126225c03f877f0efa1bd448f837f0392223405882d1020208945f341018906132c077856b111605541bf8cdf06c22a2c2ce82cd0bed02d611087c90396290c1ee88090c0e2ebc30f40b189b2291c39686f7150e160c2c087c904421dfa03fc89510fe29ac0b880b50d7e309444986f50d8e225c48f86911966053c36481dd0d360b44080807f01622214270888b0a76221c3be877f1b5e2b4c2b583271c7e0ecc44085e7175102c632a801b0a8a22a471384f5007e08ec6c980b080ff1a6c0ee8a6b016a1afc3648cb30d8e22540b88c250202224c37a891f0d22053c1688353086e220416688850036151471384f500fd0b3644b84e10f2e222c29d8887047b16d471f4101912e225448f8691029e224c1688051110a13cc08084e106a610dc4458797110216745fb85cc80a3006c59b8b511c4e014420782cc8203225c44a891f0d22053c44982d1110a13cc270888b0efe36bc19385cd075e16e4144803e816b05c444a887f14d61a440ee869b123e0b446108eab052a198c3688853112e053c11e8101075e1a3423c80ff110202d41b08797189204a60418b0a8203053c2f68129024a04b405a810105b736bc3d3423d923e225443f81dd14d61a440b88c211d561b4444b885301ba060c36988910dfe1bf416d837f066e00fc083814100b2225448f82950d221a3444585490afa08f42ce85d8866f22540b88eab0dce2d720b8c87f112a1a6c0e4891f06fe05c435f8cb30d8e224c06e8a39112d05c63ca8895066e22143328170866f29ac43f82d1123e1a441a98361110211e44498367055e1a6c1bf8381110e1e4c6968c9f0eca204c5c8872919a6088419b447990a6053c1a08744870329ac44886910d36247c4498a471116055429d86fb0e4e1e4c265859d01b2285c2fb417190fe29ac44a836111021a440ee891f05a205c41c08887017632540a4814f13a6223a0b8c01b052a214c0c18171029e0d04581438194d6247c44a86910702006c4488893149e222c2a2864b0eca1b8205dc53f003611e427280bb007e280407f8b0289cb021c23cc53f16a108f60a48a9d010e08f432b812e86ab006c3328df484370a3c11e84ce83bb29ac10d84790d36247c1688691112607740a78355110a13843638c21148d138626c85cf112e1eac396826b15d60ee21aac4790d361384363835489c311e4348891f03ba22540a7821b1126173c34d889113020d2c272826b197e223c64a855883bb086c449869108f21a6c44a891f0db632cc44b889118420b644478655148e221400d838103ba1384018447991161d9444b869b08f222443be8daf0ad62e52271c01b0cca138c2a28b3716fa2c5a51cc77f17f228e4394447990fe29ac48f889511161d9444b869102aa086c44981c906fe19e437589810df600c423c8a890b0e2c5477b8a39967208843e446fb8dd6225448f82d1051e08f450e83ae88df0d2c5a4421b8d36225433186d110a61b4c35f821b14d6225448f829505a21a44237888a8437224406e88950cc6247c14a887f06fe29ac34882db112e1bec4f2821a8df7247c0a7887f05a2221c4ca89dd06a622045c183ae8437223c7558b6d0efe28e437d8b1f043630da5d4c0cf0f4d110e32a853b1b66391c0d88442974328b45cac33d1717163c717410b86a613641bf8b7314ea272c09880e902160ebc135872d0e561ac435786f716f12dce2d585a90f221cac111884d1c2e072a51ec5a10ade28f25b0c4691c5d2b763d4897906960d0c4d08d8909da3b0c6e88d350ee113ee63e85f8880b1bbc31b875f14fa) (ReplayFast.packedGroup 6 0x2e8204bccc51bde1a4c19e847108d210dc01f8b831bb501fe37b8dc880232ce458f8dc90f25002e0ee809910fe247c1bf8035112e002c4428097111600444438c490306224c53a89cb0f2e160c1b38369131e0502008c1011102039c44a891f00220dc421b841d00fe196c6be864680ff02c40808881123e004421b800b110a025c4458035112e039c03f81dd01320dfc168889309c228f4179811f8e2214f2058c1011102247c008843701ce002c44280971116225401a889700fe077404c81c906fe04c41ce8399023e224c26c80b1111a195451f81f0823f196c5a24011812e225401a80e700220c9c0ee891f05a2047c1d88a9d0f56196c5d641f1947a177c2ee856b02e31674717411f8016221404b888b112a00d444b8011064e247c168826b052a224c3d584d907661cb4098877b0bbd025e0088327112a077448f82d11c6e077448f8155001621fc0808881112a00d444b80e700220c9c03f81c906fe224c04b88870a76036435682f3111a33140b88655086e00fc41086a281b336bc3be858d0ad614b471785f7083a1fc204bcbf911020c9c6698ca519be28e46d782150dce30845168105007b0364349400b8202220444a8035112e039c008832700fe077448f82d10036197c64a803d112607cc44581550a8a33040288b37023e36a404b888d076604ac19086ad160a07c4223800b0be20b6a0f9c1dd112a039c64a8d41123e00d444b837f0afa2b52080c89510fe039c0ee83610202221464a888703e6265444541f383ba22540738101110a3254443801b0306224c01a8897123e0b440aa85451b52041c4f78e3e820308841358183112621fc01a889700220cbc1b081dd123e0b440f987970afa1dec3968dbd020108860c18893002221fc01a889706620cbc44a80e7064e07740e4891f06fe0b440f985850afa1dec4458155075e047c4428a390dee1bd43e481010e59047e00d8c950a8a047c6d4405182aa151402841f38306224c008887f006a225c198832f112a0d8407381dd0f2e2a1c2ce888d17f21e5459c893b0dce1ec417b888b0886221a0c1c0e7123e077444a8011064e0a5403f865b03062b9c02c8a9c83071c345988750807b060c01d803c806b08fc44a887f123e077403f8011064e088444580e7006a32544438c49055e299a01ac87f123e22540ee807f00220c9c110888b047e224c3bc80e70c5e02640e4837f110a136408480350dce0e040f94035925e088c39583391022205c40a88230f8a202c00a827b085e10b401a8c5c847f225448f8011064e0b4416642218f42133c3c7828f0b2d039e43f888f01ce224c612823f111a08844d9423f90fe1d9444b891f047e0ab401880dd01ce224c612888f00220dfc5fc8bbd14e2371466f42ad90fe039c612888f055a0cdc44842ad90fe039c4498c25111e00441938afd177a210c3ca888106a60ab41b48af50c7218f457287d70c160fd4003804107ce119c1e7423f912a21fc0738c2500220c9c03f891f051e062411f83a31122081c55043a390fe039c6128337111d039e43f888f01ce2244755833784423a42073c89510fe004419382d103ba247c14a8d2311161c7c04c837f0cf20cdc16688971be22c7c42187bf108e1f4c2be87b70452039c35d827f0282379219bc679112a21fc008832705a2077448f82951a46222c38f837f059a225c220857d0f6e379c6f88b1f0d721f4c50f833101cd08861568794840b1a4c54080d988d200c205dcc7d18a102c644b86ad016100be06a8ab10749004605d88970442224c44a81dd005e036444580110dce309419b8c9503e7191c1fa876517710046008887f0176225c48f88950442224c49788810686036444581dd05a20cdc57b820503e6033c2c987a7020a16745b841f383e600c2102c3430b22016418f83af01aa0a2401f880f08c107ce48f887f112a24bc440834305a2287415a4011923e0b4444a81dd00fe21fc11080bb112e03644458893125e22041a18205075a00bc19b83a30eca22340f98dd9110a00444bb43a38eca247c168889503ba01fc4458343040a0eb41ce81f31b2e2c9444841f3803632540f9888f0876199a102c78f00b20ecc1d88af7029e0a3c2f140d990fe02ec44b81dd123e0b440aa87a10746247c05d88970f4207740aa8221112a0b443738c21040a165465183370a7617fa017c87f0176225c44a822103ba247c16883370a2e0e0444581550f4214ec1d186e7184208140178ca301b10e8e3ca892f06a622041a183b2870321fc44988951672077404c81c9123e0dfc6678b1f0fae00dc3e18827101a00541d1888f184a1e541c082ad18d90e8e44a86550cbe22344bb8884870313646168d0c855f169c157879886931e842b4878e866f02ec44b822103ba225448f82d1070205543d0833706920a3c1dc4381910e222c62485a70f250cde43f80bb112e0884449807f123e1e842cb8d210f1e00b41a18e1511020d845e0892f061a224437381f70e6102ee43f822111261e042c285870176221c27b896d0efe2ce456986b50fa902ee3c085730ad6077448f8cb71116055429d858d0bee132c05d87810b0e161444a887f0442224c0e4891f06fe1dfc59c86ad0d6a22343e486550fe902ee3c085870ae616142b581dd123e21fc65b888b02aa22543bc822111260b443bf8b9116721ad449d82f7110e))) (q (q (ReplayFast.packedGroup 6 0x33c0ad405d85ae2b02007c00f1105010e27b8c6f14ce2fec3e58042801f1d9402e83571126119c007888106a60d7c1ae8885164a0e3444641438e261c44177803f0ff60bfc0488a20801f01741ab888108ce224c02e835306be0d6c00786e70dde1bd403f8791051e050c442428f96f6228c48181fd083610743f382ef0ff611020a1c7e10fd60d741af87d306ae0d4c33c83df164a13a427c842b17f639b4061873b0aae2f3450a400f86b60d741ab835f001e050c45b88b3055e22c20a1c885051e223208bc7130e22050c08b428f8b9e0f7c1c387930b3a04cc15787dd051e23aa157c3df09ee0aba217cd09007d0e361ef8387131213821c3c4f908561e4c73685af0f450abe4c78e6d0fa6087e39d8bf0828716e401f400f8dce1bbc37a879100fe1f4c3f587e1043e003c45b88b311623a140a1400f86a619e4278800f11b22354036c42b03be01b4533400f89f22dec176800f0d261144641855703fa030c5fd400f8cf224c44a0831f017a003c69f8556843f228c44f889d0776050e1ef8bfb1cda30e439d850680bb1d9402e8794826715a408b893909c1045e389871101df00fc06a87a680bb224c233805d111a145c37786e701de041c45f858d0ad211dc3d3843308d213cc01f8d27022e074c30785f702860ebc099414391b6313429480591d05045e37384cf15b6045c005814311622aa444e41439a4e145c099c6f50dde0e3c0a18825104604ca0a1c7250e462a9c6b48a1482671f0455583df0e4a1c8c13c842f142a25c43b9801481df1bdc37a87cd0fe61f4c03f85170dde1b9c2e7838701de050c16f82e1033604cc157862510dd066e2e78cfc82871f4c28b85cf033622c467e80e589f210ac252882b071615d4072850e81df1f343f987d30b9e03bc16f82e109e21e5c2ce813311b602bc157413389f20f7c1768e6d0e76050c6bb821f071903be3df88370fa6145c2e7819b11b613c427c87970b3a02bc42d842b026611e4077868088f31cec204442b89f22f1a204c4db1aee1cb21c3c00b0dea1bdc3e9807f0a2e173c442819b87be33f427c82ed1cda24ec39d8ac317cd017623388930dde1b9c0cd805d11d233fc27888b7170e167423c81fd9206312c32781b70ced0176233889300ba14ac443405d83361bdc37a86ef0dce19e42e7877900fe1f5c3fb87c3104e12640fe82df05c2005444283df085e10ac39084d5142a25c458c8605182e01742c48cff081107f61c387db0fa613dc67f8cd50e76139445887cb1056009c1f081fd0a22125c30c44e58fee1f645308a1517ce16243038ac309aa12fe559817e893313c41e5ccff110d0e1e29088d483371bd433c85cf07960b5403f819b116e236447488a3053a2e1c16b84bf13e10b5616a82d719150b56295889e83371bdc37a807f0fae1ffc1c388b111aa227414e82d505ae2b046978cd5033632f21c3c38705ae126444f43878fa614841c38499893222621e5c6e7079623a44518cff127215a4270803d0b3a0d1c4ff84e510bd0f2e373853d117e041c49c84e1007a163c1a380cf079600fa29ec6f70dea1b9c2e7807f0a7a235467f893912fe138229ec00b0fa614841c3887e8a430f7c3e98cfd09f20bb47368d7712761cec1c4868f043d14767368588870f13dc66a8bfb0e760e1c283cc17142913d60708554807b24c401e44f1927213842dc858f007e08341bb89c289d3163427044e582a20412270c569144a11a42388b4300622b5c0678d1e899f041c45f858d0ad211dc3d3843308d2033c01f89310c2e00c203bc0771642284a25fccd50a3a319c415449987be266424084f70a5639b42888037124e1f4c39d880517ce285464684978eb6316c60b416182c2287a241c4f90b5e2e5c2ba868088f3320c51244778b1a2892237c4db173d119e3b28e00874b296460586eb1b7a04641d24461919224144838aa31145115658d8cdb07ea01a403c8b990592111e04c82fe81c7000c1e080e28887307c4414441859e06dc17f439d873a231a216c4670d25103e234802f0acd0f7644288871a9e223a1d9c8870b5a1ce21d7c88305c2215a0aec2eb02b90eb66e7888684072dac443400980622d0c1018009063a163463184751c5d0e961e4895a87470a943dc439d86ae22d21ccc30b0aad0e56152830912aa115c22a892880db01b428f413986ae22f2099c389071604cc09c438190b22154459437d9ade1e4c2d088e68013080c53c8463001108065588b6f0e6211b4100437b940e11dc01d84bf15490cfe4638c1313b6228219cc8b518222a5219bcb8717c50c866dd88b285b711ac5c542cd930a33fc47341ef8cde1c140f742af90b60b8446142ad919e2a44464428f8c021bc44b74139827235da0f6c8c90e7e18620f5c7970dfa094c4e08818825b39c460588ec824b07ac0f6866b003d04860a482950eae21ec4c68497025a0494090428388e21a4a13dcadd107d09ae3cf83951d860df43c784f11ba1097e0a484e4847f13040c642218e0a0a0a0c6c207031a10dc2ae871683e70d0c04b8cc50e2210dc1bd400795fa07c4305800683e32bf431c8637034a19a2005c00b14d5077629d80ba830b2ce43c985010f29060e0c281b103d905060c281b104bd04060aa80b1086e040419f82b482030554516810108d22e0c082803082033b8c01f80e78b7238ba058c33d0b8a) (ReplayFast.packedGroup 6 0x1c7c1b586e71806220c16b862f06d6266445f83c10eb6331c58786030d0622dc46c82ed01810f0616b84f90ebe0a7445d88b1116e1bfc1ef82ed12c6249c7368ac31275055e3ce85690b1a11dc3d3834d079a055c296434d869a3462004c0090733220c43f835b1dcd0e0e3ce85690b1a11dc3d384591bae050c0abc5350a763282004c00f0eca08dc004887f11060d6c3ca88bf0dce300c27c815704c335ac3af415789f2002c3ad888d1122221465483df12c60bb47368ac3143d0026007879d0ad2163413987a7092a033c21f800909da17d42fd853b02ad08de11b8261001e385449587970b3a0ecc360879d0ad21e3c4d3888085ab1b043ce8569081e0fca157c89d1a9e227a03bce1500160dac4cc82af118a01dc44d42af9c2a002c16a828f9426331c43f42718e0e1b043ce8cc51502165c3c78b4309da1b0c131c65b179d08de3b282370d2e15a4007827109de1e7479482398bea17ec31387a6846f08dc138800f0cb213bc3ce86970ad20dac56d86e70b3a2d7c3a68e2f0dae08e211bc271001e196444184ef0f3a2d5c468803f04e6098c147823684c7003c13884ef0f3a19644688b57007e09cc4418263051f1b9c3ca835b18e1098e007879d11a21d3454c878b1646098a139c5690e7909c6138888314fe3b9c55d8bd11e2e0d6c3c887c7139e227a138c00b04c22b6c2ce86970ad222047178c8313c221fa130cf2b001e002c44187950f2e1b9c2ce86970f3a15a43d380cf134209363c7832716860e242768c4e801f1d94007420b8b1a074a036ccd717f900d627c85ad14fa31844f7852b0f2e1204220400f9852003c036803503830ebc3128b80806b00d40074133860204cc61987950f2605fe08c8c1a801f003c44141438b1a14b2072c24d03821c4c63e400f8286003c157806d1126039429b817f152a1e4c2ce81c115361f3a0e0c24d1596243a0bfc6e7049a3092072c92b15b60dac4b9859d01ca22dc451890315d22922072c9731332120428b85cf00fa22e4452829d19e233f4072807e82870abc0368133001e224c21285cf0286070444682a9090230cc45f87d310661f5c3ff84250b9e308c27c888f0c0205fc4d941c18382228c67d89028383120461988bf0fa620cc3eb87ff18461e541ad8f170c0226cc27c817f82fe082c3af4143855e01b400781c1049a1b9c50e8142849b105462684668383223400782af00da098420a88930266120461988bf0fa620cc49387eb060210942e781c1043f1b9c64741c18c9e070434a87310d321a6c06e8451081213e41f085710a2504ce27486cf0265075e1c78de3071505fe3e9833b004e0a3a0aec65f18bd01b6614806d001e0574441877503ae12fc0bf88b31e1e23aa0bfc4250b9e2a5429587930f2a12044c784f711720d6c49380370fa618043ec8801106618e43af817f0417133c012846e83af075c54a88b283af10942e78a950a561e4c3ca88bd0b660d743e987c11066087c01284db173e1cac43580190706075c24b415d80da003c0ae88e9105a241c37b86f5116e242446486e70b9e14ac5c3807f006e200448188c9041612945d3887504e6228c16b8cd51055082e48184f71192122c126872d1566397c13988a3053a01743af816b035105760ae888283370f041cc415d80da0abc0ae8c430cf214ac10585ad0b66308c27b88bd121a1f2c3818601124e1d7c3f082a5195a1ee41ec83c704e238320aec6e700da003c0ae88ef03360b7c16b887104e6227a0cdc8b306ae1bdc37a86e708ba01fc072819a88bb22cc1ab82d51a4e09cc31d415d801e11741d7800b02ba2e020bfc7d310661cec20483e1049a05fc30f445d912613dc29586f70dea1f4c03f888106ae1f2c24c8cd50e7505fe30c860702fd0cee49387d312761cec1f08e0c84e311fc22e424386ba09c41218cd9090a0cea036c883111a01b444982af110e003c21285cf1ade045c6b384f713de1e54240835b006e1f4c4008833043e009473684db0e4e2e7c30a875f099e26cc44744cf82d2069a036c89306020abc00784250dde1bd437b806d11d2240c27b81170b5a318445f8cff08831efc0718cee80db309437b86f50dde0c0433c8425022e22fc03f87e1110e22fc67f85ad06b601b21c6c58f007d0abe007838d08820aba233cc7d00f91106267846717be2334467873f115e10942e78c0b0dba0d942204467884a173c27084671176142c19b8e41030d119e34e86eb08cd138645e8a9504b222f47208336899f23245f08a95116d11e627b847882ff1cb4559827702fd12fe4678a95117912663ec8cd51056009c1f08cd7097e187a24bc36b152a057442c44798c061e5c3af85b50b660a8c1528619152a0f6437f8928871b21b400782af071a0c0421288931122096455d84791192240c393879312e630bc28087db0d0e1a84124863888f3220c2e7825908cf1e54240835f08831c9c51884a907c231fa1c6c26110da0c9644988910dd621a2130c4150a6e01f46ca865f0b8231f44108531167e3bd43f382611a020c921c3c70111dd0abe2e7800f10da221c4418893084a308427b87290e4e359c1388cd7055d05965488c1d02ca0e92157c2bb18fd0a3e4198478826715a423b84e90b1a1e9c2198471068a081c06a803f087e0c741338e7a801f003c61441178ad204cc08b85b90b1e24e401e803f068e)) (q (ReplayFast.packedGroup 6 0x399c5318b8707ea22dc0fe8939084a00d401e8593068e033c4a981ad0f1d059637b86f51a820594358816c82cb35046bc86f70dea1e5c1af87d30f7e02f44148887004e13dc63083fb02ca12c20f2cc911c3a374a0e8c89303ca223406f887f0dee1bd41ad82d703a21ac43578723026e0e3a0e8c2d706b618bc56481d113ae1b9c2ce8885082a288c296853f002d07b609b8bbf0bbd079606f887f1a82275a0e8c2d70dee1bd426c8e49148a1e1413b807f006e1f644008b550352292a0b6c6af0e4204dc2ee4165878a252a06fc009111502f66bc8a1f0af6315a023cc290eca011c55d800904b202f446688cf11921cfc46581ed03ca3a9c4ad8d9b055a30bc31c830102ce08640fd40bd8012011c12c8893017a145c06f8af711221e5452c86a11bc2120466789270f7e1f845df882919a2136409c890315060f0c2a3850c827305b451840df84b22a5447d88f71b423a8c35080de817b0024023889304b202f409c88ed120a242c2d28d79050104e612c8a9515761e4c3508a4f1cce39cc1c3863901bf37541d240bd952a23ec47b89e71b421a840b240478eca002402380bd0012079419c8891199e074205ec1e511fa244c4838139117a02f435286a7152a158449e867f143e12945df830d0622037c28c41e5918e2f7c46688cf119222bc376895b163a1b743ca830903f2249c6078c1c83a3378424089270fc21bac52c8c0b152a16844848ea502db235c18b40bd817a23f44898139117a37843cb87950ac2167440386ff120e180c47e88df082a14b429a853f00d221943b582e114760e3c0eb80a506560ca40e888fe817b02f419c8a2f02da293c190416d9ce20cdc45e40478eca011a05fc8911a76222a023c047001221b41928301017e23dc4838be108c2291c0db874111b102fe6b588931122220c4458c210c361a1c6678c0b1bc21a840b183c8808f002402340bd97be2dda023cc21001f31243c940099852220c0078009008e09440f287650cf202f445f888f13aa326c708892711020d5c1d981c10fb613e4446843b085625843af84a502da287c05f8310817b1b043ce888106ae2e1c54a859d0dce0c1c05e41e591060b5427c83010eca19e445f888f1936275449387e103ca0704446843b110e10ac3af8cdb19fe013428f41e585aa1d9444789d5117e326c3eb88270d820fbc3ce824d06a62c942cb878f168613b40f288e5179e08e43738ab10e6a10946b78c6d0a8a064c43c41e593aa22fc64d87d70ffe13e40e483530552223421d875f099e377437387911bde0a5c361842d0e361f9c0f24251801e002402386c10f3a18bc383827119621a5424681f70cb22204441800f008e1b0433c80090f3a1c7c1ab8b87152a26642ce80bd117e284c12382510766219c44281d317b2215a05ec5690f4e1e3c05e87a483230f6c1e98a93143d02a634d89a10c32037465c406181120442023c76511060644054806111222aec023888f1d5618dc57c83f515e5011e27c8abb0ebe2aec446888f1d56221431b8ddd13aa2be46a18bfb07f2327c0b480470f710646054806101eb221c7558d6e8153018455d8009001e1e742b480a90b1a11dc3d381d308a2183c2fd84ed04e603d43c7869b111e06444f588cc84e715a43ce811307e502a644180a900c206464408eab152902a62b4800f00c200243ce81130f1e2d0c0548191047319cc47240a98ad21e74089878f168613b413982390b1e02a401f419189da2aec073866b072608e43a6828b0b1e1c72073c887111e3aac77f40618012003c0c880e70546220c70d871f0b9e0a3c4408a9511221bfc030428f91020d5c14742c780be2f5a151c00f0012220c0738191079609a61ab8880842f0d941b1860309f2307415182a50616155c6488c53072a19f422b8575126a186a073c1910f3a15a41a680e70b1a11dc0e987a7079a183c29a85f301222b12073c8830f3a06442b4834d01ce2e044408357111a224444382690d361a943cb878f0b6a0c9c66a838b042e0e22134c88d1122221c23c888081cf15a432d81b71aa619346be83cd01cd064644181910f3a0c141a9834504d20e3417f8889058e0bbc63e8a27037a139c38684010ea6183c3c485fa871b32143fd406189f222344488d6b10ce221451b82bf0ebe0f7c5fd87df106639b40238d5b00c10d160c8830506ba0d7c1a982a9110e35ac69785ad14ce1e4c02689ef0dce2e3422a430589f21c7c2e783cb1c3622fc3ca87970dce16746a981d3111a22446b5888510ce215c25c8ca907be20cc6ad408585a20ebc5c08987010a0782147c97d1aa509a632d81b71a8e33da11bcddf1aa506463ce856904e635f46a981130f1e0d145a18ab5032213b44728cf3158a111432184351802119424f411384e615a44d0878b019e056c1c687a6801330a43b28883001e08dc08983830012002c33c871f051e24ac70a8269114631ac4524269860a0dac4f882b90c6a18c427c8268851f21fc005835b049b1b043ce87950dce2a042cb824c8227003c00486c10cf21c1c1388695125607dc4408e150c5e002c38f831506d62b6c4cc8113051d0c1645f8157998e2c3a004c76500110306373874b0ce1002606080091256055c4538d431149055e060800f046e0e0c0048abb06d613e451a8304818300244958237001e1d940ab8e150182228c5ac88a68183) (ReplayFast.packedGroup 6 0x1ec56982c0812b224c44681e503ad01c64c88ae0808701c404a888d00120aa4317837f112630cc27c88870b5a33fc4e08d6f163631cc03f88190fae010c41383c5080e066c6974071911a025444981f9022e220436e81e50012045c44087cb0ad206b46c8862f0f42173c3bc888700b225b44e08ae1124e1f5c41381fd0ebe18140b88425080e34b463080710b3a215c050810a82e3221c44286770086107c0b841fd8fee1d6c15284b90f720f6428e8a5c83f3224c2b481d71d0e07b652c83170b3a265a0f2c4f7110d075e4488c2110da221c5488c1d1816256c15d89c102c60c2410c83c8812b02542b4859710fe075c0f288e90b5a33fc5458353164a22da0ebc1e5120e24146aa88e8835b06b40044095812a224c44681d710fe079627c8169910e2b4c0b441d78016173c08b8e15110221fc0eac6dd19e20d84545892f155233f403f80750a3630f204ac89300121e8443f82030016025470a82611d0a283c2a0409580120d0c3c7809511210746004834306e21e3c18f80c7126106b62dc80a10f4e3484064893082fb01d466d4169910e16b415941658eb638d206fca8b13c216746418e2e812b2964605859d06a638bc04a849280bb123c239404d925a172a013c56d021900260268009004e017433c871f1116037c5f5810c81bf19e438f8a5101bd04362d084f9087212b40b4850d0aa231cc64d83bf0a11037e2b685a109f210e40b284ac80bb1d9402e407786b2362c6b8405d9852220c013804d00ba01dc0ab826880ef009c026805d02ae1c7c00480df02fa014c4408049170e2c743b68077133207243e9880703ae22342e989610fa61f7c3008bef143e12e4086822e82fb009c026805d0012223c0ab8881196201220abc6c1005e055c2c8840e82af34245a1831f06460de4103803f00620cf42c98952827b02843d38593006101de09e832b071501760268679004e1c7c004807703a224ac441805302fa38541b58de11332055c0d6805d0ebe21fc52d82b883a301340138f2b0d821e543cb86e70b3a0a0c6f78ad70b26081203bc00900a6009c02686790e3e18bc0e8892b06d62b6c03b81d50b3a145c463889b115e16ac0ad41d59c2a014c1b5888b1bc22c3c590887e83a3013401386c10e0e1a4c2348283005e33146f7820516860c7c4cd859315ad0176300863100ba228a0d6c899116e0b5c30088430f2e16a42d5855b12c21f5c5df81ad0ebe296c52541ad8eba344c6c04157914a22e416b829d151616ac0ab417d91ee228445a88f905ae0a7430088431a5e33c467e41698af62c220b2c56d0b420f5c45f81378fd6018627c806081871b9c68a404d8eca013461440798c061a9c09b40618a1e030c648404d809a0184013871f001231cc03c88c7119a23245f58453157e02f62eb843904b901e6026800900c21e4c45f8b8700f223dc482856d09f21bf40f2850e80f3013400488bf00c2009c38f807911f613e42b681ab095901e66398793004e1c7c15f86fd1066114c06f856d157e0752026c0611682220c4468061017a286c5c3804d00c2009c004879706a6059422f880e809b018431780270e3e0134476879318e637844f78a12809b009c3cb879318e637841a986e70dfa1f343f481690c060aa404c8887180a34bc026807882d3221c6028c6100d20fd41648b9905fd04de0be861a817b01843c98009004e01844fa88f711f6180c37386fd0dfe02f43cb8353073a0d5c0b288ab1112203a05ec00913ce239c15480270ebe14ac3cb8a6718c20d4c034804d07ea0b2455b8b99088d018600481370b4216bc2d685b1118e23ec47384f9017a23e4609833f13b625947488d4313aa064c0b483531b4a0184167413781be16a42d580bd157604dc46688c911961be431b8e911d62093c64f816d1032247418481f9181e1d7a0b6ca5b056104de05e8abb026e037c2d585a90b3a0e640b689051cf2240c3ca89d506a600dc3df880110620aa431b8e9107ea0014030853482db037c05e85a90b560e6455d8eab11222a54154879506ba00dc3df8801100a20c44478ddd000a24745c78248817b220c44681370b3a009c00480bd152a323c0b2c881015e338444480911afa00fc601841d106902f606f80270012014c44887910b5616a437f8ca9127a180c38f80bc82b72aa400080690132338209bc009189102f64198a37017a2efc50f81ed026e137454f838a817b1a9c561861a814316445b04027804e29aa01ac1ad12a5009e3b28883111a1de4004802700a6222c05e889317a600d428b80a10b5616a45e98a95111e10ec6ee89b70046090c19d89270f7e07b441484d90a8e0f0c73640bd984a009e3b280271105024e49c803d0b260d1c06787a7008f056c4074027911a011c01380df112600245e98c8f012602863cc83851af20d7c1ae84d10f45024e2d585a90b3a2f4c029879506ba249c11880af10ae110c67080690142016c02f87d5182e0e4404940478012009c06f8893063200d601a8bd31a821e646bc835f06ba1e8a01ac5a909a20e12013c0df1126011c00487b303a2014c01a888d0dee1bd401386b10d5e1c843c281ed00fd009e37b86f50dce05946bc879706be1f4c05e802708fa221438c8c191aba219a0b2c5ab0f2201fc0b282770de61cb20b2cbbf16320f7c1f0888512761c646838cd8806b1b9c317816511d2)))) (q (q (q (ReplayFast.packedGroup 6 0x349402a894f15ee16842e1820d041e1b9c37b86f50dde1e5c40c81071a4e045401f89cb0bba34e446a84cb11d6104c2644025804a223202ac00906da2074592894f041a083c02a402580460004004802500e20124440836d129e07dc610895b112101c6011802500120004445809d017e061c667888100e230fa05fc00905ca0d0c1b6881d15de253c4e682b51bda084a04ecd63199e220436e8b1d124e01c63f08891017e04e2012c023000200240128049111622041a1836d103a2c944a7820d041e02f402ac0d5019e00fc49880310d26131c050402580460004004888b199e01540868425004a072415480710b56220436e87d70ffe3094447843b013a3772086c88b004a042c1fa854d00e22bc46a0410b936e078a038c025184a1e4a02ac009068602f40264025969e350403840018002224a008ce671515000643f802300aa211401180550016009404c8e15000200440e48ccf167233c449387d70fd61ffc04a88808023168454580108003228445a810b19e20d8449785170001042e67c88e70b5a074202ac89300aa223205ac4d916e5015602a887f0046222c05f8ccf16722c7c3df88310272224202ac87f00460094445810b016a043402a40e581ca219a02acccf00a9043649881f3001102d600483430169042e1808010809b00241a1804c81df203c07740118b420042023c02311150096023802500462112008c56d163e04dc00840bd89f215b42a94047912621fc012804706022dc44468c2110da224473088671ad62ce4342861b0d0e01e40bd81fa808f224c02380231892011c011888b0b4216a40858054808f224c011888b10fe011c05e885d10be037e27b8b1f056502f665a8886808f008c012888b017a00241a180df008d03966128a77111d037e17e89510f261e5c66786e706a6037c60c805481bf09bc12b8b9d11e9011e445854d008e15ac53a8884817b008c33c830101c902762678404812b2ef45bf8aa9053a0d8466e4025812a00944498023012a0c044458f250b52037c212809d18422234448887f18f204e43f08184813b039444585a10ada2964639845301790256011810d012a31240b1887e812b008c005810d1c2a037c04a81d1022e16742d4809d00aa224a04ecd95167a0274650808d08e203c208bc10d022e037a04ace15084a222c2d08117012a21f208bcec90f261b9c588410d8cf2008c004830106860394026c11702661e34077880f125a1cdc0268939007903be21980ee81cb222c2b685a10872043403087930fd601fa06fce010046007c0e4800b01ca04f470a815b10fa063c06f856b03aa25a436e81d1199e10e439087d314ae177c474885d02761cea0eacecb16c9037e011801f01ca04f40ad80df110225a474d84bc831f21fc0c786ef177a2e1206fc02302b6007c072813d0016220406f887e831f3854005887f02c6399c7658dbd0dba2dfc67887d71baa340a0b1ca8b16c9056e011801f01ca04f470a800b02c615ac0c7888103a210e40ad418f804603940b1856b003e04f42a6818f0b3a066a0e8c8f711fa22840ea88b4837f11c42e383ce833714b42978dd7194203c20c7c4bd0f35058e01180e5003e04f400581631102222c58e815b90fe145c545892f06c216740ad41638a9a058c2ce8ec882c738bc3d38dd70a6504f60048343022e04cc3c781f3027a0e5c1cd84370442130209ec66f00120d0c57a8b25129e063c4a283ab03dd013600483430056033c4a9813d067a0132099c11700121e0c498824503a2254c19e803e808f00241a1810b008e24c43c6880f0a5a375c717404780120d0c01580cf008e04f208bc0090b2616444988031040e08fa085c0090216164c2c887890062047c0c6410b801207cc3c181d11b22024a072c88b11261904442409586fa0b34377879119f20254451889f09fe259c302875e812b2a2c1c0406b96c60b72028c62310cd012e00487a1086e2c944a7859700d5010e4438a7b111d0096012889280830bc402840238eca008a01ac84d049e2f62012c89110fe2f044404023911a010401a80430096224c00484eb0552145c2e7837f111e10ec612885714fa26cc4ab87950266008c08c824f11020cec3ee8025090501ae0e882a68097012c4498c3300ab223c43f843b184a18e44b98a7d023205b2025c0090f4215a423b858d02161e9c2348471199632840dc4041911a00d40218009008213ac5a780e50cee0b1402583f510ae219c60a88848097295456581be808301544498c3309f2002400585170f4221fc02c8b3900d633c43af89270c0e305c025888106862c944a78af50b2e083402081d118fa1252035c00900b21e8470a8343164a253c2cb820d0f1e31f434d807d02c9012e554806b00950156004856908ee1634085846900fa13cc4bc8e4a80872234449804311221bac5488a31062e302c52c895b183a058c1258219061207ea021c4f90ad207b44484035911a0254021803500121e8402a8881112607942e78779022d05c61b9803e822f221c36e898f1382249c3e5843b075a07f4697410b8ad22e5202ac00906860db440e8055129e2bd417382e5041a070c58640358012224c08588e912061bbc53d8ed90ad200d2085c0091126002c2e7810b0eba0eec27c81d50ad23a1401ac343069224c406780348217221c449888f0876309443f89b312d6) (ReplayFast.packedGroup 6 0x44422403d8012000400786c1007a011c1a1836d103a001432e8af5041e03dc65d80cb156234140914047801e3bcc007800906fe012402388b2807b0004007815710890046004879f06860db440e8117019e035417389a102b219741da82931351003e3b2800100aa0024007801107e2018401e854b009a0f7400482950f3e196c6c581e9013e1e245a3404d80120d0c0898348807b0154443804d0b5a13fc01e80010022003c030806b013a180c4518a6510bd02764538a6510c501ae70a8c64809b00f4000800f0022018400483f1052a1e7c02a85691c2a152c026865b1b162d1c01f85b901390186004879f00d5013655d8d2e808f16b42b68cff087231cc0308bf50fd60bda008c001001e011c01e8009052a1e7c02a8011048a0134475809f0e1a2d5c49f409f80120d0c06d8437165a00fa026c001008e223c32d888b009716945198c608023385444081e50022012c5ee875e809738543af8603114e277447d40118022228a023c0470c5e0432023c03d0c5e2aec02a800f0002011c025866b01cd012e0048343052a1e7c49b89a10f12254c06789f31601011e70a88810ebe0eec0508715125d00f60008047111e003c0048001008e1b0402a804d07e200f4157809f0096197427387090845027e27c800b1c2a22043af8b7f138e06942d68946807b002436085690692027c0d6834b156200f2026c0010cf21c7c08a805503ca013400789b88143279c4ee83ba801f000408580550012003c1f883dd00121e7c14a82e502120fc402a856906e600fc273858f1699003e00080a1017e38b4007410b9c06002205fc0091c06223a007c055001d0286000800905ca0a543cf80a115620dd408e83b68143042c3608009052a1e7c3a98bb1188232ea035c15504f6384a02ac76500d6002400080bf043601540508eab052a04b40448cc90242203c29a8ac712b2257401f84b71bed04b60048eab02421e541a982850275048657b888a8143000402a806b017e028433c871f02290286096800905e2086c14a879f009a048440780a112f2079c5a483b913d226a40a4826b04022ac404484211bed0456013888a817f000402a806b017e04b409989a10db2002414a866b0f3e24644bc8115135204dc09c813b9da2220209cc2e506e60ee44078aef0f4d04de00480cf048a2722099c009052a19ac3cf891912f22ec4599878f1ae6099c5d5412d80120a54335879f123225e43608bb11b0e2ac44fb815f13f102fe035854d00aa00040968115026600243cf82e5017e264c407852f0a5a375c71780f10b26051a099c055157601ac445888510fe223c7558d1d163e07c2096c06b0a9a015400081150242203c297852d033602446eb8ab11975048636080090e163b8c6208d74822b0154035810d911622340d5888e80d70004035800902aa086c178853b0896324c690406b821a0154000806b0229045e004834311c1045600482e51576223400483f1052a2244442888f12c628a40bc81930249043602a800100120fc40358abb070613e4086875f0d360594446410d801213e43af888d1c2a19742b5850d07be2212035c00100120fc402a8295021601ac1c1410b80121b0414a879f05ca0dcc0848ab1007e139c6fb4109829a0dd41db406b80121b0421d806b156237dc34984ed09ce11cc6eb8d210ec217ac298406b8076012c70a895e80ab01ac000865b00120a543cf8055192a105448c8979021235f43aa8b3f171104264fb815f19c10156035800900020a5432d8055008e1e7c084821b0fc620f43dd8c411c2a1b9c6be8121021623dc4518ce5116d042e27c8c1d15ee23ea084c009052a196c02a854d0216011c084410b911a13e444586e31109042632d8d8b0fca203c20d8ce1194208b2035c00900020a5432d83f100aa011c0e48d8b13ca31f401f809d00d6223206dc0090686032621b83b4813b00240a685690f4e1dc406489a080d7309c448888509f20f7c43f8449146e14342ba822680ab0b94568801f1419011e004879f0e0e1b044d140258a6e01aa000c7650001008e0c6833d0b8900060008892800b00241b6894e800300040118009004a0154023800517c2241404e88b70092036c48181091cce29f2084c08919922bdc4078e230a69027669287d0800b011c02a802500020aa40118009013a01240e480db04b22aec0848af70dba2c746678ea70fae1efc2d28e730ffe20c44768005136504260448cc915ee203c08540db95a230d43cb8995025902760238055004a0004004809d11020db469280db129e096408440db80120b9c0118343103a3494292840b19122cac563814f00d206f404080db083211ac1e783d11462214204ec04700aa002400080250046027412c810d11761a7452388b10f2616744278eca821b015412c8047004a0004004836d1a4a253c084c1f712b63a5204ecd6315a222ec7658a5880ab22340128001004600240238055013a0122038c08900e2097c6648d3c813b027404c82a906fe1b7458e8ccf021a350453e88eb0212077a086c10b0b3a0432085c089176614d429f83f5021504364a68796813b0724173809915a2057436e8b1d199e1f4c3e08015013a25dc35e409d836e1e5c3c983530dce2824327806907ea299c54b88d480ab008c0008025008e015444040718a7e248a02ac2a900120dfc180836d103a)) (q (ReplayFast.packedGroup 6 0x3606a8689001a08b203bc077026d044e224869e8097012c091407786fe028401e802700ee045c328811506fe044a08ac9e5080610dc38780390b76045202ec6510e0e0d6435f80970d2620e451f862d124a017208bc077108902862b785a115a901de013803d052a0dfc32880bf00ee02842be87b701361a6c6c582ab0b3a221c08ac9e5086e00fc06a80f10f4e040c24881208143220413f8211022901de14a86510e0e1afc71280a1012e01dc316843114450456440887f11222c744978b2916da24ca050c6510e0e061a013c88b004e0282062c02f1a1204540624027911604dc013804906fe15f43c08327108a223c4338ad50e8e16742d081311121009e44580270143028409b40c59a1203bc01f814906f20c7a050c03d0c261c7c2be87b708721e042518229111e220c6e689d50aca1f4c6bf87df091237942868515027e08ba013c88b0142031414a837f007a198c08b802702260632013c71f0cf21afc0138147025a048c0ac814f027226546398b06828f15f43c082ab064e16740984117818a0284180837f007a0aa408b818d0afa026c25188eb02fe23b208bc36d0e3e19e435f8027015a00bc37381c50f2611a408b40a1818a028444540ad805e3c5434a8693040a0a0c106833d068202b2050c295007a198c0c7812d1be202840a3860915f22bec6a185ab06a601ac0b6813880d705a4035881b170611ac20b83e7079d028638f86790d7e009c01780a10b3a04c43d380f109222e0a050c79305561b9c2b580a10d29063e14a80bf0f6e15f434d84390f02128c15583270b3a04c4035889110fe223c3048d4302db05b4514406b86da34940354131805e03c419e8b00818b031444541138136221a062c37f018a04dc4478881112215f43db8ad516521aa42d4827f172e350a062c295007a198c309871f0cf21afc09b888f110215f43db80bf087209fc3c08df10eda0c9c19780370f9a35fc40287ed09123794089850d02621d7427e884b018a0d4c5c9831503ee13020c6c12d02b22be40a3411390fe223c09b88811c2a3b441b08b7f155219e46228112830f1afc5e5417f9a862be40bf8a28830b1cf40178b95085d03265e28707198a1a4c0648c4104c505ee1b68d251c320c745778255076905e63be8aff0ad603ba0bac1b50e260dbc1068ccc82d334ac1b98a04800300045424165800216620b1c00105d1035e00080d682c30004169415f8002234a07dc00101f50576000842682b700041a84159800239d20abc0010e91053e0008dfc829300045a941478002245a09ec0010f5504ee00087ae8273000445641378002225a099c001123504b600089108253000448041258002238a091c00111e50486000859a823f00041a740bf8b4202fa08ecaaf0579045e2ce80f0822b203c19e80f08227068c653410d8f522ac43a6874f09ce33aa085ce111a92287a073c1850e55037e3598db081b704a402240d3823e250a064c0c90e99032e20f89528193310434940bf95fe15bc34d82aa817b13fc2d68d6f12da27046398a12815b376c01f40ab86a62c4a054c153001d028610680ee813f1c1c277865904d90276069812e812713bc32c874c80f309f449d895709522b943fe860d173e069a036c4f713de01b45cd804680d738f470c40618f5205546ac8e3a80ab0a544cf87a905ca042409281b31b4631f4702402f819e2c9c017404d98761e5a023c9c11c5501162c6852e807b00043b340118b1a01f2007c341019100263d4829505ca04240f0400581aa1cf46558a2c80031d9400080050022002436087a105ea01640078d890b2e0a4c012caad0769003e00487a10f1e34841cf83a109da37043b84005801e219c002888d1122180c008804d1102002417a8079146e009434d89a116b6186c06e83d902f60582012c56900120d24690839f074213b474b89ed0ee100164468005001200443d0802502aa00f41a1831b001205543d0805909f20ed414981690b2e14ec27d403d800a224444084f91339009615480090022003c17e82f4800b0044002800910fe0b9c17a4005801e219c448885700220014446871f0022173c012801109de180c00487a100f2220427c8c1d0f960a940548bf30ad61e3c00480110f420bd41d085fb0b3a085c3cb402580f2221427c8a3707be004c68d82c70a210016448887f111a00243d0803d09de180c00281f700120db43d080450d0e35bc34d888713fa0092022c00906861b9c75581db1b1e2d5c496854e807b00241a1888509f214e41ef8c770a1900463b28011007a222c446887f110e312406f403d800200f40078045108a00240498db7008d01160078011007a0004004879f009222041a18045008e10dc293841d13ca2d5c29685350a9a02ac05683b905261d0c4d4865c808f00241a18285063e033c4d04045801e2aec755882e807b222c007804900021c7c013800906fe16843c986fd18e626142b684f90bca2fd46488551087211240228457125100460048001007a011c1a18011017a222a01ec03d0002003c00486c1008e0d0c1b6881d000a197457a820f041a03dc65d80cb1562070c7104047801e211201ec00900021e7c01e804706860db440e8005022e0b9c6ab8aef059e0c6c1da81750526084a023c047007a0aa4445800f00120dfc2d08049117622cc27f81eb06f9011e01e8001001e) (ReplayFast.packedGroup 6 0xc04006803d004a22140478371013a02a2047c137007a0034012888506fe0c0404780a990ae13e46888daf05da027e3108a70813b17040a687a90a76021c30e85f9025e13b407b8164811f1ea429d81551c160a3418d808f064e33d46494025815a0092027c00d06e200f44d2814d0cc21ea46888daf064e1a6c1da874b052635cc57a8ddb03160f943164027804a198401384250f520dfc180804f1b5e1a6c0608d6f11da1d1c438404f8f5212d45f28295133e2e0c42986e701561e52012c6610f52009404e80a9003a013c04f8b83073e21ca054c0250a6e198427787a9089a192c2088165007e0a34054409f8f5219d40aa831b18f9027601285370f5212d414a899f02ca054c25d80a880df04dc440809d000a00f4309871f00de223a04ec09d000a003401e86130e3e04dc44788810ae60314443809f015b05343d484ef015903162b988f119fe2fa42668780815b170429b85fc813b04dc056809d0ad6001401e86130e3e223c440809f910a1df43c0809f065e0cc41768d7e815b04dc006809d0ad6223c784803d110219842b580271122027e3be878106621db43c3406f91060d5c4c585a30aee01bc6df409d813a001401e86130e3e04dc4478881110a1db41768daf1a220cbc19887871afd027604f809d000a0314091815719fd027e04e800d007a1984002802701e90276006803d000a00943b48136804b14dc27787a91b0617d40a98c7d10a60a344dd4005807a0094328800d013a02b408480cb0b720354002873d01e215ac2c58c831bf204dc3c088530c5a0c9c08d400581aa16e401d803d000a13bc39e85630b1628b442980f101b6007404f823b08e9036e32882910312389455c862c819704243288d7d01b6032c2c58a2d10a6045408b803e8197036c6be80cb015a19442c7810c81b735f4002865109de036c51686d5050e0a445138b570bd9036e2778111003a08ec06d411195ce26ac2c782db03622b5a084c005015a194408485b901aa044439e80f10b16320c6fc88530c5a056c08dcbc302e504460a580d50b7200ec32884ef0a8a046c2e685f710a6158c5168cab06f20444712847501e104263288d7d0212045401f80cb0b1628b44298117850e1d3c2f88750819735f4328803f015a0434065865110a6096c2f44115800a02b432884e70b1e04342c58a2d10a61b541198111846a08aa086c41f1c5d042627785450236036e5ab80da800b04241b8800482131ea43288d7d0212054c08641098f5219446be8109021b214c3a6874f09da26fa084c7a90b160d042f989fa815b19442c689e5015a100c06d80d50e7a08b42c587070d7e081206dc6510bda1c3a056c65113ca16340088d8b007e035439e80f10b1628b46fc885313890276012800d007a184c38f81371102027406d8883065a0d5c443813711e21dfc2d180ad159e35fa06dc881007a00bc44880ad910e04dc0f28b2911e227bc40f89c11c562e5c5e4409d826e220401e86510b9e145c0568857019a2a3c04e810711060cb411883570712091c67e40cd9102385443f8361198e33a2056c53b01b5027632889e50b1a00245478b93080605340488ad9013900be3d4865111820d62012c025001a00f409b888f005e221c0f2881f1382003c44189d51c5608541998a2d0efe1aac5678891030a3caa007c88f0602003a017c88f004a003401e80ad005e3aac44886091106163428b81370b9e37344ea87950f2628ac1a98f2b06be074c3ee8111095612bc342868b0c7e30c40b38d44815b223c180800d007a003e1bf80ad1122003c3a38866819313bc707402f8d7e02c4017858d0f4e03c42c58a2d08e208141038ab11cb206e2056c6bf016210dc0568ab10e7a158c0118a2c801f12d4331800f1706162c4298840804b009453540a18f52198c14a8109004d00960068025014204dc2e7871f111e220444381e5110a207c3b688f107fe2fa44e08a8d0f9a249c3df80471a9a1fb441b832f021e137c3bf8429043a0f4c1d183128143009400680a1026e0316196888f1106220444381e506ae168c3bf876d159e011a050c0a1026d01de3d4866109de1afc01389bb029a16e4149807681431ea401e866109de223c440888703ca207c4e0876d1c5608545948a2d1122009c0a685b90bf501de51685fa804b00f4309871f004a04dc196888f110622041ab85a313161dfc2c2806f959e350c6bf40258a2e00342e7803d004a01bc4478881110a3aac44886090c6e0ff43c987950eda0d943ee406f8f52163422c806f0b16214a012c00d0f5200f435f806f026e223c440807710ce3aec43f8059014215ac516878105260c9c01240a18b1a2e547178dd708e214d4048866d0fcd01de44086bf0f52198c14a8d9f004e1b9c0a68059125e0edc172887e80df1ea42c6845913760a4c516404b970600c40ff83ec801f0a5425a87a9170626d442981530be6003a013c6bf02190036445871f001a04dc2d0856f014229b4014400d804e032403b803d0ca203140258049110204ec32889e5001a01bc0af84d30f2a1b9c2a140c5804e032403b803d10ee033409d865113ca003403784d3043e150a006c651018a2a3c2dd800c8193009c03b813b026e00f43288877019203360668882819327946c5880f007e041c06a87a70ad61df43c084a30d3608a444185650192224203bc0771115))) (q (q (ReplayFast.packedGroup 6 0x20644be401b85e2055408086cb196628b41a08104801b16d45da4009826e222c00d8009001a1a44002888f10fe215c449886714fa03940cf85ab0b521d643ad811c80370724004800d0d2200141bf8c251116223c43f8857112629343c9897306d20d9c2d487d30fae1f0441380b516e6006463685d5056e0292006c009000a04f40ae8c251116223c4498af705b229f407988910b3a3504440800d02f60c9c5c187810ad62d82006c36d02d2206c293846b082e003441a4009826e002400d888b000a3094447887f1126219c526879312e6067c2d585a906ce1f5c493882718d2135c636893b09b2212200dc88b000a006c6928b4a80370014004889310c21bbc4b98a4d06a62e944434009826e0dfc004800f0602001401e81c9184a222c4478893149a1e4c4b9888709ae2dcc05a84cb0ba222141aa877d0f020f441d48a70802f24ec3e480e6801f00143744009800a0024445888f11262cec00288931a4a06ea004c00503920dfc004812500e205640b14009825a0014099812902c2035c5b98162800b29ac0028009001602140074009802e003c002800b0012219c00d862314d5006e002800b001e005c010803c802f001400b805314d5005e5358005001e002c701805105a20124440840b1656322438681bd0102106448a803c801f29ac012800500160b44447800f00a20ebc14a87a9007a028425a8663112200ac6a18353076e0ec407d8153023e2f944a4400f802e221c44780250b9e001400582a90e3e0264007888317020b7c01e801b110a0ffc1d3801d0b66275446e400f813204dc00b8887111e00942e7800500160aa438f802710ce00f40f2802917d2207c00789c111021db449387eb005a167433a888507fe372c69b820912762adc08781cf065e0a94757830e805b223c01280170f261c6c03b8eaa80570db425940278f520a54002800b107e384c0aa8b930e5e198c01e402594d6001400b8887111604dc029801f86fe026a00ec3a70171005e5358017000a002c168801d0f5201840288295026e00f433180a1096a0094755801f14222cd459980310d36054c50c402589de14dc5f2802500aa18ac14c401d8382002a00bca6b000a014c01e801d00a2198c14a8017026e02fc4454017800a0b44005803d003a014402982950056198c00b801f0a9a2844407852d0a5e02447544017800a002c0298051004e0b4414a802b004a005c04887e7001a11ac0b8402b835e0c0a00bc017101e14d2013c36d00d5009620684111726206a00ec03d000a014c00582d10112349400b8137111621143318295017e26f414a86630112203c29a8ba31726131420b84b70ea2214c2de82c2802f014c0058e39110100362068b2e800b007400680170d2e001200ec37f003a0c0400b80250c5e001438f84f9110e16b44b680bd138233fc6398cdb1636038c40c8113124d00760068017004a18bc002871f1c2a13e444385ad017a19ec6d78136801b005c0128005001a0074443823705fe33fc1a98ae2803b009400b8005013200f438f8029024635bc0618b1a801b005c01e80250ca2001400687a900120084013814d06ea00742a5802b005a040c0b2849d09da126c2fe85e102562b62016c14d0f52324c6578127038900ae00b803d001a00940108005005e220409b84f9005a188442b401d807a003401280170f52008401383750012007432884ef047600ac02e80d115b2129c6ab8e19192e0712015c00d007a009400b8005005e00ac06e8881026e00b627c888711222ca467f8d6f04a6011a015c005007a003401280170f5200840138009003a0dd4429809313760a4c01883e91aca0fd432282cf00d213e42918886804f19446be8d311c6624542a5803f0832130c68585f50bfa1d3407e8852804300243d4815505ce3564010803b081500863288d7d007e192448a84e7037a10643a6808110a6018c4f14017807a0034012804f004201bc0158027002d00ae01e800d004a0014027802100de19442e0807d003e005c01682fb1c4e00e401586bf10a61b4c59180670dce1ccc03281f50c560dea033c0c71b66023476280ff08c500ae00f802d05f6389c01c802b0dce1c1c032841b157a2742032c08d00ca3b1403380f9143a04ba016c37907c500ae32889e51b662a64032808d1d8a019c07f802d08e60fac316869302e5005e01e800d004a013c010806f0ca2170403e808314060bfc01580170d3605dc09b402b8ede1b9c1b580910595005e04182ff002e02440de82c91d8e019c016802b07d6062c316408381061b9c1b587ad0f29020e32489af032624ac70a82b910fd008601e865113ca35f401f8a8f1482282c6238d8b04b6008417c80170ca236cc29d8083016e14bc03188530bd1013e0068005004a00f402780ad06fe184c38f8137110a15cc27c850f0f0203ac014850d1b961df45388229032232043088d7e80df00e432889e503b9013e3d4865113ca35f401f8a8f148229bc5058c471b661924468828d1b1611ec276802110a603ec6b682fd0a76020c059401b8cc213bc2a280c91306006c17584c50c962d9c018815109c5009e00b82ff01220a6a012c02500de0c040028137111e220c2b984f90f021df4199833513aa326c45f810b124e122423f87eb0a2500960378005001a00f409b888f004a221c6a78885009e009a012c13706fe) (ReplayFast.packedGroup 6 0x2da2009c0050002224c4c78883026e000c5dd86e70f2a371c5fc827c801f000c0028001007a224c4418481026e145c0078f2b0f2a168c2f789990f2e1b9c5ae844f17fe041c008c01d00121f72007c00300022eec00786e70461003e5dd8921159a0f8a006c0af11560ddc40740078006001c01e4003800604dc15480050002223c4418893184a36ac4b9835d17f2373403c4003800200144478f2b0eed000653581370002002c007800506fe224c443800300a22fe40068daf1a222fdc65240038006084401e4001802a0044001803d001e001400085cf1126221c42b886700262214329881f00da31a44ec8ce6802700b40098017014e1e0407480ed05c5005e4c78013004e005c49d807f124e00d43ca40178b6a013200ac00f000a005444385ad0f261b9c35b8c20802b00040aa8011000600f400780051126221c433898f001a21fc59c8ad30fa6079440f81c7008e220410a86b518d228b43bf86e718420c9c00b400d800a224c4c7800100060054440800d1c7d005e04b81051965005617381551362102c2928b2b170606f42b182db010100460078011000a224c4438857131e000c01e81c90002173c317837f042221fc59c8ad300e600dc3eb8801002a22141fb8d81057a06a40b58d2e802b00144498b39131e2b4c3e987ef0f8201cc2128019014a207c0a24011800600f400780050422224c443887f131e2ce456987bf1062004406f8bf71aaa33fc0be851e802300144498003001e00f40008041042221fc44288871672263c56987cd0fda1f5c3ff81c906fe02540f288811b96207c00d8c21002d003e00080030022002c00a8051001e00f200ac003193200f2008c0210046004442b837f003d00460118021002a000c000801110fe221442b8b3917f200a4433801300560094016893b0b0e029c3c0402d8d6a09d43bf822516e900ae6938de8805300140018001007a008c2e78517002a215c066802117f221fc59c837f039200a43c98795002e04641a980dd0b0e017c3ee8ed50f021454250814102ea32cc19383d1007e06fc6ed40298006000400286e718422d7404b80ef0d9628b200bcb391b8e005a013c6b309aa1df42438bd4804b01fc493808b0f25008e010837f0046037c5fb84f90ae636bc68889ad14e1008e000853b02aa026400a8003007a145c00280110286011420d841d010e015c05d802310ce21fc0cb88811e32036431480d305e5008e17886550512060a00ac003007a00041bf82a919320084007885710ce005400fcbf701be13e4688809f1b5d005642b803d0c26145c2e78011110a004c00a855f011616dc3ee883b0dee06640ca87d918d2060200acc730f261e5c37a8c3b1c7e2062007cc9914e500060008136800f311c4f6800680030004443801f111500060008049001e002c0198050801f000402480050006222c449888110ce333c0078857002a221426c8013077a2e6c60481350b56007200ac03d0ca6311c20a86e70c9a15f43ca879304ca1e041a9859d064e001c137400f800a224c4458003007a34940ec887f110a2ce458f84d9077a212400e4007882a194c5298aed0a6900060028003000e0b440058d63169e31d4440889110da00042e4888b1126160466784cd1815001e0e48003000a0dfc01e8c991116224c43f8015163e333c59c87d3100e176c440800f110a13646fd80070dce30845ae80970d3605e2007c88b000a2c7c42b8893001e1d7414f82a10f6e15fc35a8c0c802b001444981c90a2e18bc04c8c95110a136458f8ccf16721f4c3eb87c1104e00545db401d999e249c1ea893a801f1d0462381930dce0af43c9806912e9002661980df0fa9000e09b888f0012000c010800502ba0b644488025001e221c612800b14fa010c2da85b3003a1e52007c00b06da349401180511036003c0b4402580422204012888717d208f453e402580422fdc28b8009000a008416c8891184a000c00585cf0416014453e87950eda0d4c1b2881b0fba11c42508dbd0d3610f2007c41708da0f3c27c8573180d001e11181cb0e55000e01080090b9e0dfc002800f111e309416c89730f26046401383ad01be30cc014887f10862bf449387d70a0a1f846e38003127629dc2bc860b0f02116c27a400390861f4c4198807124e1f843eb8afd0a0a037c16c8025039615e4395878109b6038400385550006116a014cc3301be25cc180837f0552349440c8857034230bc27c85731a1e1ad4310850d00b61ef2013c88f004200244b98005184a1e4c08c82d91122003c01e80270b6601ec00e887f10862bf449387d70f72360428180750c661d7a00ec35306020dfc154801d103230bc34d8028804f25cc3c9811906a60b64448803d0b9e221c0158867004621fc4218e428047009c5168563093a008a015c97305b222443c9888717f2046401e85cf06fe072400d8857005621fc42187dd0952255c11187590c42005a015c0b102d100a6058843d007e11a406a81c4804f16343d380cf01de2d845ca804a801f0084002888f110230944b9879306ca003c44385b31c7d003e010888f00120b644488005184a1e4c2ce888117ee25cc1b1836506a6003c2e785170fba074c25084a91b7a255c57288570e561a6c305860d087a11c440d81b910ce01a40e681c70f6a028a012c6ef1672005a010c0051125007618082411c12)) (q (ReplayFast.packedGroup 2 0x168c2f789990f2e0e3c6938010800f001444980011106120409b8dcd000e22fc68883330011001e0028001001e219c00a80031106224c13c8007110a0164006885705fe06745ec4015800a224c0008883026e1ce4118832d0f222e9a007c005112600044418481007a04dc00788870a56263c49380131e56) (q (ReplayFast.packedGroup 1 0x2e041d78ad1110e004c01e4005800e221c00288930002220c240813703ca37340b78046800f000444180051126003c4338279090204dc28b80071e56) (ReplayFast.packedGroup 0 0x14d6000c00080050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h26 h42 h44 h52 h58 h59 h61 h63 h64 h90 h122 h127 h188 h191
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1034,Z1760,(R u57 Z2490 57)⟩,⟨⟨Z503,(R (R Z4049 u26 26) u90 90),Z503,Z503⟩,(R Z1189 u8 8),(R u6 Z1918 6),Z2706⟩,⟨⟨(R u70 Z677 70),Z4145,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R u57 Z2078 57),(R u63 Z2823 63)⟩,⟨(R (R Z870 u2 2) u26 26),Z1590,Z2343,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3641,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),(R Z1795 u67 67),(R u122 Z2578 122)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4069,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1232 57),Z1958,Z2757⟩,⟨(R u71 Z721 71),(R Z1478 u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2862⟩,⟨Z911,Z1625,(R u63 Z2385 63),Z3306⟩⟩,⟨⟨⟨Z368,Z3757,Z368,Z368⟩,Z1110,Z1841,Z2627⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,Z1354,(R u71 Z2000 71),Z2781⟩,⟨(R Z760 u8 8),Z1510,Z2259,Z2897⟩,⟨(R Z945 u67 67),(R u1 Z1653 1),Z2415,Z3351⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4026,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u71 Z1152 71),Z1880,Z2685⟩,⟨⟨(R u6 Z641 6),Z4110,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1394,Z2038,Z2803⟩,⟨(R u1 Z795 1),(R u63 Z1547 63),(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z981,(R u42 Z1710 42),Z2463,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R Z1772 u3 3),(R u57 Z2499 57)⟩,⟨⟨Z510,(R (R Z4054 u26 26) u90 90),Z510,Z510⟩,Z1194,(R u6 Z1924 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),Z4151,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1439,(R u42 Z2122 42),Z2835⟩,⟨Z884,(R (R Z1609 u64 64) u160 160),Z2353,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3651,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1077 6),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u122 Z2585 122)⟩,⟨⟨Z559,Z4073,Z559,Z559⟩,Z1322,(R u7 Z1968 7),Z2761⟩,⟨(R u71 Z729 71),Z1483,Z2205,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z921 u3 3),Z1629,(R u63 Z2390 63),Z3310⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3820,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z610,Z4095,Z610,Z610⟩,(R (R Z1371 u89 89) u123 123),Z2005,Z2785⟩,⟨Z771,Z1522,(R Z2270 u106 106),Z2903⟩,⟨Z951,(R u65 Z1670 65),(R Z2431 u127 127),Z3373⟩⟩,⟨⟨⟨Z474,Z4033,Z474,Z474⟩,Z1158,Z1886,Z2691⟩,⟨⟨(R u6 Z648 6),Z4125,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1408,Z2048,Z2807⟩,⟨(R u1 Z806 1),(R u63 Z1553 63),(R (R Z2328 u105 105) u125 125),(R u122 Z3089 122)⟩,⟨Z994,Z1731,Z2469,Z3427⟩⟩⟩,⟨⟨⟨⟨Z141,Z3598,Z141,Z141⟩,(R Z1051 u69 69),Z1777,(R u57 Z2506 57)⟩,⟨⟨Z519,(R (R Z4058 u26 26) u90 90),Z519,Z519⟩,Z1202,(R u70 Z1940 70),Z2742⟩,⟨⟨(R u7 Z700 7),Z4156,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2844⟩,⟨(R (R Z897 u66 66) u90 90),(R (R Z1613 u64 64) u160 160),Z2363,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3670,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1093 70),Z1826,Z2607⟩,⟨⟨Z574,Z4078,Z574,Z574⟩,Z1333,(R u7 Z1977 7),Z2766⟩,⟨Z739,Z1491,(R (R Z2220 u105 105) u123 123),Z2888⟩,⟨Z928,Z1635,(R u63 Z2398 63),(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3854,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1852,Z2674⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,Z1375,Z2019,Z2790⟩,⟨Z778,(R Z1533 u90 90),(R (R Z2297 u61 61) u173 173),Z2908⟩,⟨Z963,Z1693,Z2437,Z3380⟩⟩,⟨⟨⟨Z481,Z4038,Z481,Z481⟩,Z1172,Z1895,Z2695⟩,⟨⟨(R u70 Z661 70),Z4129,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R Z2059 u72 72),Z2812⟩,⟨(R u65 Z821 65),Z1563,(R u42 Z2334 42),(R u122 Z3093 122)⟩,⟨Z1001,(R (R Z1744 u66 66) u106 106),Z2475,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3610,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1784,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,(R Z1212 u72 72),(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4162,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2181,(R Z2856 u127 127)⟩,⟨Z902,Z1621,(R Z2380 u106 106),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3743,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z1832,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z578,Z4084,Z578,Z578⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1993 71),Z2771⟩,⟨Z751,(R Z1503 u26 26),Z2255,Z2892⟩,⟨Z935,Z1639,Z2409,Z3319⟩⟩,⟨⟨⟨Z421,Z4018,Z421,Z421⟩,(R u71 Z1144 71),(R Z1874 u5 5),Z2679⟩,⟨⟨(R Z627 u69 69),Z4106,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,Z2028,Z2794⟩,⟨(R Z787 u72 72),Z1540,Z2304,(R u57 Z2926 57)⟩,⟨(R (R Z976 u52 52) u148 148),(R u42 Z1701 42),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4043,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1181,Z1905,Z2700⟩,⟨⟨(R u70 Z670 70),Z4141,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u90 90),(R u57 (R u42 Z2070 42) 57),(R u63 Z2817 63)⟩,⟨Z845,Z1572,Z2339,Z3158⟩,⟨Z1022,Z1749,Z2484,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1035,Z1763,(R u57 Z2493 57)⟩,⟨⟨Z504,(R (R Z4050 u26 26) u90 90),Z504,Z504⟩,Z1190,(R u6 Z1920 6),Z2713⟩,⟨⟨(R u70 Z679 70),Z4147,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1429,(R u57 Z2080 57),(R u63 Z2824 63)⟩,⟨Z872,Z1592,Z2345,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3642,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R Z1798 u67 67),Z2579⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4070,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2758⟩,⟨(R u71 Z723 71),(R (R Z1479 u89 89) u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2863⟩,⟨Z913,Z1626,Z2387,Z3307⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3810,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1842,Z2630⟩,⟨⟨(R Z601 u5 5),Z4090,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R u71 Z2002 71),Z2782⟩,⟨(R Z761 u8 8),Z1511,Z2266,Z2898⟩,⟨(R Z947 u67 67),(R u1 Z1655 1),Z2419,Z3353⟩⟩,⟨⟨⟨Z448,Z4027,Z448,Z448⟩,(R u71 Z1153 71),Z1881,Z2686⟩,⟨⟨(R u6 Z642 6),Z4111,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,Z2042,Z2804⟩,⟨(R u1 Z798 1),(R u63 Z1549 63),(R Z2324 u105 105),(R u122 (R u121 Z2974 121) 122)⟩,⟨Z984,(R Z1716 u2 2),Z2464,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,Z1773,(R u57 Z2502 57)⟩,⟨⟨Z512,(R (R Z4055 u26 26) u90 90),Z512,Z512⟩,Z1196,(R u6 Z1925 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z694 7),Z4153,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R u42 Z2126 42),Z2836⟩,⟨(R (R Z892 u66 66) u90 90),(R (R Z1610 u64 64) u160 160),Z2357,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3661,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2586⟩,⟨⟨Z560,Z4074,Z560,Z560⟩,Z1323,(R u7 Z1973 7),Z2762⟩,⟨(R u71 Z730 71),Z1484,Z2214,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z924 u3 3),Z1631,(R u63 Z2392 63),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1849,(R Z2643 u113 113)⟩,⟨⟨Z612,Z4096,Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),Z2011,Z2786⟩,⟨Z772,Z1523,(R Z2273 u106 106),Z2904⟩,⟨Z952,(R u65 Z1673 65),(R Z2433 u127 127),Z3375⟩⟩,⟨⟨⟨Z477,Z4034,Z477,Z477⟩,Z1163,Z1889,Z2692⟩,⟨⟨(R u6 Z650 6),Z4126,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,Z2049,(R u63 Z2808 63)⟩,⟨(R u1 Z808 1),Z1555,Z2329,(R u122 Z3090 122)⟩,⟨Z998,(R (R Z1741 u66 66) u106 106),Z2472,Z3443⟩⟩⟩,⟨⟨⟨⟨Z161,Z3599,Z161,Z161⟩,(R Z1053 u69 69),Z1778,Z2541⟩,⟨⟨(R Z521 u67 67),(R (R Z4059 u26 26) u90 90),(R Z521 u67 67),(R Z521 u67 67)⟩,Z1204,(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4158,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2845⟩,⟨Z898,Z1614,Z2365,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3689,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),Z1827,Z2610⟩,⟨⟨Z575,Z4080,Z575,Z575⟩,Z1334,(R u7 Z1978 7),Z2767⟩,⟨Z745,Z1496,(R Z2221 u123 123),Z2889⟩,⟨Z929,Z1636,(R u63 Z2399 63),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1860,Z2676⟩,⟨⟨Z619,Z4100,Z619,Z619⟩,Z1380,Z2022,Z2791⟩,⟨Z781,Z1534,(R (R Z2299 u61 61) u173 173),Z2909⟩,⟨Z965,(R u42 Z1695 42),Z2439,Z3382⟩⟩,⟨⟨⟨Z484,Z4040,Z484,Z484⟩,Z1174,(R Z1900 u69 69),Z2697⟩,⟨⟨(R u70 Z664 70),Z4130,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R Z2060 u72 72),Z2813⟩,⟨(R u65 Z824 65),Z1565,(R u42 Z2335 42),(R u122 Z3094 122)⟩,⟨Z1002,(R (R Z1745 u66 66) u106 106),Z2476,Z3472⟩⟩⟩,⟨⟨⟨⟨Z187,Z3611,Z187,Z187⟩,(R u6 Z1065 6),Z1786,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,(R Z1213 u72 72),(R u70 Z1949 70),Z2753⟩,⟨⟨(R u71 Z714 71),Z4163,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,Z2183,(R Z2857 u127 127)⟩,⟨Z903,Z1622,(R Z2381 u106 106),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3752,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),Z1833,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z579,Z4085,Z579,Z579⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1994 71),Z2776⟩,⟨Z752,(R Z1506 u26 26),Z2256,Z2893⟩,⟨Z937,Z1640,Z2410,Z3320⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4020,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1146 71),(R Z1875 u5 5),Z2680⟩,⟨⟨(R Z628 u69 69),Z4107,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R Z2033 u8 8),Z2796⟩,⟨(R Z789 u72 72),(R u63 Z1541 63),Z2306,(R u57 Z2927 57)⟩,⟨(R (R Z977 u52 52) u148 148),(R u42 Z1704 42),(R (R Z2459 u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4045,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1184 u8 8),(R u6 Z1912 6),Z2701⟩,⟨⟨(R u70 Z673 70),Z4142,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u90 90),(R u57 (R u42 Z2072 42) 57),Z2819⟩,⟨Z849,(R Z1585 u127 127),(R u42 Z2340 42),Z3178⟩,⟨(R Z1025 u5 5),Z1751,Z2485,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1037,(R Z1768 u3 3),(R u57 Z2496 57)⟩,⟨⟨Z506,(R (R Z4051 u26 26) u90 90),Z506,Z506⟩,Z1191,(R u6 Z1921 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z682,Z4148,Z682,Z682⟩,Z1430,(R u57 Z2081 57),Z2829⟩,⟨Z875,Z1595,(R u42 Z2346 42),(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3644,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),Z1799,(R u122 Z2581 122)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4071,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u7 Z1965 7),Z2759⟩,⟨(R u71 Z726 71),(R (R Z1480 u89 89) u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2869⟩,⟨Z916,Z1627,(R u63 Z2388 63),Z3308⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3811,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1846,Z2639⟩,⟨⟨(R Z602 u5 5),Z4092,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u71 Z2003 71),Z2783⟩,⟨(R Z763 u8 8),Z1516,Z2267,Z2900⟩,⟨(R Z949 u67 67),(R u1 Z1656 1),Z2421,Z3357⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4028,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R u71 Z1155 71),Z1883,Z2689⟩,⟨⟨(R u6 Z644 6),Z4123,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1406,Z2043,Z2805⟩,⟨(R u1 Z800 1),(R u63 Z1550 63),(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z986,Z1722,Z2465,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,Z1774,(R u57 Z2503 57)⟩,⟨⟨Z513,(R (R Z4056 u26 26) u90 90),Z513,Z513⟩,Z1198,(R u70 Z1935 70),Z2729⟩,⟨⟨(R u7 Z695 7),Z4154,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2838⟩,⟨(R (R Z895 u66 66) u90 90),(R (R Z1611 u64 64) u160 160),Z2358,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3663,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2590 u113 113)⟩,⟨⟨Z563,Z4075,Z563,Z563⟩,Z1327,(R u7 Z1974 7),Z2764⟩,⟨(R u71 Z732 71),Z1485,(R (R Z2217 u105 105) u123 123),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z925,Z1633,(R u63 Z2394 63),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3824,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z613,Z4097,Z613,Z613⟩,(R Z1373 u123 123),Z2016,Z2787⟩,⟨Z775,(R Z1528 u90 90),(R Z2275 u106 106),Z2906⟩,⟨Z957,(R u65 Z1679 65),(R Z2434 u127 127),Z3376⟩⟩,⟨⟨⟨Z478,Z4035,Z478,Z478⟩,Z1168,Z1890,Z2693⟩,⟨⟨(R u6 Z651 6),Z4127,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,Z2051,Z2809⟩,⟨(R u1 Z809 1),Z1561,(R u42 Z2330 42),(R u122 Z3091 122)⟩,⟨Z999,(R Z1742 u66 66),Z2473,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3602,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,Z1780,Z2547⟩,⟨⟨(R Z522 u67 67),(R (R Z4060 u26 26) u90 90),(R Z522 u67 67),(R Z522 u67 67)⟩,Z1207,(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4159,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z2853 u127 127)⟩,⟨Z899,Z1616,Z2369,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3690,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),Z1828,Z2613⟩,⟨⟨Z576,Z4082,Z576,Z576⟩,Z1336,(R u71 Z1988 71),Z2768⟩,⟨Z746,Z1497,(R (R Z2222 u105 105) u123 123),Z2890⟩,⟨Z931,Z1637,(R u63 Z2401 63),Z3317⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3868,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1866,Z2677⟩,⟨⟨Z622,Z4103,Z622,Z622⟩,Z1381,Z2023,Z2792⟩,⟨Z784,Z1535,(R (R Z2301 u61 61) u173 173),Z2910⟩,⟨(R (R Z973 u52 52) u148 148),Z1696,Z2444,Z3384⟩⟩,⟨⟨⟨Z490,Z4041,Z490,Z490⟩,Z1176,(R Z1901 u69 69),Z2698⟩,⟨⟨(R u70 Z667 70),Z4132,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R Z2061 u72 72),(R u63 Z2814 63)⟩,⟨(R u65 Z830 65),Z1566,(R u42 Z2336 42),Z3096⟩,⟨Z1003,Z1746,Z2482,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3613,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),Z1789,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z532,Z4065,Z532,Z532⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2754⟩,⟨⟨(R u71 Z717 71),Z4165,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),Z2188,(R Z2858 u127 127)⟩,⟨Z905,Z1623,Z2382,Z3304⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3754,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),Z1837,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z580,Z4086,Z580,Z580⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1997 71),Z2777⟩,⟨Z755,(R Z1507 u26 26),Z2257,Z2895⟩,⟨Z939,(R u1 Z1644 1),Z2412,Z3321⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4022,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1148 71),(R Z1876 u5 5),Z2681⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,Z1392,(R Z2034 u8 8),Z2797⟩,⟨(R Z790 u72 72),(R u63 Z1543 63),Z2311,(R u57 Z2928 57)⟩,⟨Z978,Z1705,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨(R Z500 u3 3),Z4046,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1186 u8 8),(R u6 Z1914 6),Z2703⟩,⟨⟨(R u70 Z674 70),Z4143,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u90 90),(R u57 (R u42 Z2074 42) 57),(R u63 Z2820 63)⟩,⟨Z858,(R Z1586 u127 127),(R u42 Z2341 42),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z1027 u5 5),Z1752,Z2486,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3545,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1039,(R Z1769 u3 3),(R u57 Z2497 57)⟩,⟨⟨Z507,(R (R Z4053 u26 26) u90 90),Z507,Z507⟩,Z1193,(R u6 Z1923 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z686,Z4149,Z686,Z686⟩,Z1431,(R u57 Z2083 57),Z2833⟩,⟨Z878,Z1601,(R u42 Z2348 42),Z3198⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3645,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),Z1800,(R u122 Z2582 122)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4072,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1237 u26 26),(R u7 Z1967 7),Z2760⟩,⟨(R u71 Z727 71),Z1481,Z2203,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z919 u3 3),Z1628,Z2389,Z3309⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3817,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z609,Z4094,Z609,Z609⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),Z2784⟩,⟨Z769,Z1517,Z2269,Z2901⟩,⟨(R Z950 u67 67),(R Z1661 u161 161),(R Z2429 u127 127),Z3372⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R (R Z4032 u26 26) u90 90),(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,(R u71 Z1156 71),Z1884,Z2690⟩,⟨⟨(R u6 Z647 6),Z4124,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1407,Z2045,Z2806⟩,⟨(R u1 Z804 1),(R u63 Z1552 63),(R (R Z2327 u105 105) u125 125),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨Z992,Z1725,Z2467,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3555,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1048,Z1775,(R u57 Z2505 57)⟩,⟨⟨Z516,(R (R Z4057 u26 26) u90 90),Z516,Z516⟩,Z1200,(R u70 Z1938 70),Z2736⟩,⟨⟨(R u7 Z697 7),Z4155,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2839⟩,⟨(R (R Z896 u66 66) u90 90),(R (R Z1612 u64 64) u160 160),Z2359,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3668,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2594⟩,⟨⟨Z569,Z4077,Z569,Z569⟩,Z1328,(R u7 Z1976 7),Z2765⟩,⟨Z735,Z1490,(R (R Z2219 u105 105) u123 123),Z2887⟩,⟨Z926,Z1634,(R u63 Z2396 63),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3825,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1851,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z616,Z4098,Z616,Z616⟩,(R (R Z1374 u89 89) u123 123),Z2017,Z2788⟩,⟨Z777,(R Z1532 u90 90),Z2276,Z2907⟩,⟨Z959,(R (R Z1687 u105 105) u113 113),Z2435,Z3378⟩⟩,⟨⟨⟨Z480,Z4036,Z480,Z480⟩,Z1170,Z1892,Z2694⟩,⟨⟨(R u6 Z653 6),Z4128,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,Z2054,(R u63 Z2811 63)⟩,⟨(R u1 Z811 1),Z1562,Z2332,(R u122 Z3092 122)⟩,⟨Z1000,(R (R Z1743 u66 66) u106 106),Z2474,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3603,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1060 6),Z1783,Z2560⟩,⟨⟨(R Z526 u67 67),(R (R Z4061 u26 26) u90 90),(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1210 u72 72),(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4160,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2170,(R Z2854 u127 127)⟩,⟨Z900,Z1620,Z2371,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3696,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1099 70),Z1830,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z577,Z4083,Z577,Z577⟩,Z1339,(R u71 Z1991 71),Z2770⟩,⟨Z749,(R Z1502 u26 26),Z2254,Z2891⟩,⟨Z933,Z1638,Z2404,Z3318⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4016 u26 26) u90 90),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),Z1869,Z2678⟩,⟨⟨Z625,Z4105,Z625,Z625⟩,Z1382,Z2025,Z2793⟩,⟨(R Z786 u72 72),(R u63 Z1538 63),(R (R Z2302 u61 61) u173 173),Z2911⟩,⟨(R (R Z975 u52 52) u148 148),(R u42 Z1698 42),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨Z493,Z4042,Z493,Z493⟩,Z1178,(R Z1902 u69 69),Z2699⟩,⟨⟨(R u70 Z668 70),Z4140,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R u57 (R u42 Z2067 42) 57),(R u63 Z2815 63)⟩,⟨(R (R Z840 u89 89) u113 113),Z1571,Z2337,(R Z3103 u123 123)⟩,⟨Z1004,Z1748,Z2483,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3633,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),(R Z1794 u67 67),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z538,Z4067,Z538,Z538⟩,(R u57 Z1231 57),Z1952,Z2755⟩,⟨(R u71 Z720 71),(R (R Z1477 u89 89) u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2859⟩,⟨Z907,Z1624,Z2383,Z3305⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3756,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1105,Z1839,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1999 71),Z2780⟩,⟨Z758,Z1509,Z2258,Z2896⟩,⟨Z942,(R u1 Z1647 1),Z2413,Z3328⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4025,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1150 71),Z1879,Z2683⟩,⟨⟨(R u6 Z638 6),Z4109,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1393,(R Z2035 u8 8),Z2802⟩,⟨Z792,(R u63 Z1544 63),Z2317,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z979,(R u42 Z1707 42),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨Z501,(R (R Z4048 u26 26) u90 90),Z501,Z501⟩,(R Z1187 u8 8),(R u6 Z1915 6),Z2704⟩,⟨⟨(R u70 Z676 70),Z4144,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1427 u90 90),(R u57 Z2076 57),(R u63 Z2821 63)⟩,⟨(R (R Z866 u2 2) u26 26),Z1587,(R u42 Z2342 42),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z1032,Z1754,Z2487,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
