import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2477891 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1711436585126035516) (lf 548869) (lf 548869)) (node (lf 15369314469) (lf 11274616839) (lf 15369314469) (lf 15369314469)) (lf 55530505183301) (lf 69825364451415)) (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 119856968712216) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443769540) (lf 130307766132963)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (lf 14966972615) (lf 61030076801099)) (node (node (lf 12684861589) (lf 3539315) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 16711885015) (lf 62129856897071))) (node (node (node (lf 73733) (lf 17114587327) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 8412634141899923931268) (lf 17114587295)) (node (node (lf 1450129) (lf 3195173) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 128654135607336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 56631493189671)) (node (node (lf 119307280490633) (lf 3359063) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680295) (lf 131956697071716) (lf 34638307680295) (lf 34638307680295)) (lf 16174948553) (lf 1071985919098699946)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 1794139) (lf 132507192058031))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 12214255633) (lf 128104984289445) (lf 128104984289445)) (lf 118210990497987) (lf 1810593)) (node (node (lf 12013756563) (lf 3227955) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 50031738707987) (lf 3342687) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120623145) (lf 138555109113976) (lf 8120623145) (lf 8120623145)) (lf 1531274456545771540) (lf 68726792429645)) (node (node (lf 10805829785) (lf 11275378728) (lf 10805829785) (lf 10805829785)) (lf 140200551866543) (lf 999920078253801626) (lf 1974385))) (node (node (node (lf 1286289) (lf 3178765) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 15704342545) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142154308) (lf 15369789603)) (node (node (lf 14295474325) (lf 3359043) (lf 14295474325) (lf 14295474325)) (node (lf 132503030833321) (lf 126457259802696) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 128108474212521)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 1540282755446358086) (lf 139104396091565)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 5570601027) (lf 14832853149) (lf 8892402629997261095088)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980484285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 97926681079912863791333380) (lf 69825364418639)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 131951596797976) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 125909316706469)) (node (node (lf 6715326495144419672198) (lf 3342667) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (lf 1712209) (lf 13355938164705535279146)) (node (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 136903762043033) (lf 61030076833871))) (node (node (node (lf 1122437) (lf 17114833137) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 16107044871) (lf 127005875298467) (lf 127005875298467)) (lf 1630279) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3162407) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 139649252048936) (lf 4228259887) (lf 4228259887)) (lf 120410416439491) (lf 1612349146650951718)) (node (node (lf 972861642219094152) (lf 3490135) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841239) (lf 128658296356966) (lf 105015642841239) (lf 105015642841239)) (lf 5704933443) (lf 62129722712141)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 4228309039) (lf 52232909905947) (lf 131407411994831))) (node (node (node (lf 110512261243017) (lf 3293443) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 13422362641) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 1859683)) (node (node (lf 46731190509587) (lf 3359031) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 128108608659625)) (node (node (lf 102815008792731) (lf 3424613) (lf 102815008792731) (lf 102815008792731)) (lf 991257) (lf 121510599237829) (lf 132507057873125)) (node (node (lf 2617548835) (lf 12483338298) (lf 2617548835) (lf 2617548835)) (lf 860289795624386718) (lf 51133398294605) (lf 1657386792662171696))) (node (node (node (lf 1417349) (lf 3293453) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 16643981329) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142154248) (lf 15772442819)) (node (node (lf 47830836387863) (lf 3490115) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080961228892078224) (lf 138551887888456) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5302214727) (lf 136904835670185)) (node (node (lf 6241361947) (lf 3342703) (lf 6241361947) (lf 6241361947)) (lf 105016045559963) (lf 12617996332616565440534) (lf 9298240007368016167084)) (node (node (lf 8338730055520019054755) (lf 16107217008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13624713411) (lf 139103053766861) (lf 203416228479026)))) (node (node (node (node (lf 1204359) (lf 69826438225983) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 14227767303) (lf 56628540137507) (lf 56628540137507)) (lf 117111747289283) (lf 14967070935)) (node (node (lf 927837191354318982) (lf 3490077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 100066832859176) (lf 12684992683) (lf 12684992683)) (lf 58829174300739) (lf 130307497435301)) (node (node (lf 1253401) (lf 3244369) (lf 1253401) (lf 1253401)) (node (lf 12617924772) (lf 126458467762266) (lf 12617924772) (lf 12617924772)) (lf 12396716465226540220432) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 136903762026697) (lf 69826438291535))) (node (node (node (lf 1105927) (lf 2089201) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 16912449543) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 56630151028807) (lf 9371950412022486253726)) (node (node (lf 5570224147) (lf 3326247) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 117659958689846) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 128108608643239)) (node (node (lf 32437673631771) (lf 3490139) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465887019158) (lf 139653412798566) (lf 104465887019158) (lf 104465887019158)) (lf 5839151123) (lf 59930565189677)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 12765561280206010400794) (lf 140203773452495))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 14362001425) (lf 1400875) (lf 1400875)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 10268876947) (lf 3359035) (lf 10268876947) (lf 10268876947)) (node (lf 62125695688745) (lf 131953878499386) (lf 62125695688745) (lf 62125695688745)) (lf 14832738507) (lf 136904835915977)) (node (node (lf 120409073885339) (lf 3408231) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399027) (lf 990910679573102740) (lf 130307900350669)) (node (node (lf 2886000675) (lf 14228168788) (lf 2886000675) (lf 2886000675)) (lf 1144019320927797406) (lf 68725718605853) (lf 16175194349))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 17046683665) (lf 837765199746654370) (lf 837765199746654370)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 47832447049751) (lf 3211591) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 125358553464916) (lf 3691405331) (lf 3691405331)) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 85837127663781805736280084) (lf 3457393) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911276715) (lf 118761685827734) (lf 9298240007367613317292)) (node (node (lf 10773096719422698307588) (lf 16912523388) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 15235375299) (lf 14832803997) (lf 3080313)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 14630469639) (lf 96218610196643) (lf 96218610196643)) (lf 125907840344261) (lf 14967038159)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 117659019165736) (lf 15906250925) (lf 15906250925)) (lf 12175328513094859710530) (lf 1062975421309026468)) (node (node (lf 88520954929301) (lf 3424597) (lf 88520954929301) (lf 88520954929301)) (node (lf 12617810068) (lf 138553095848026) (lf 12617810068) (lf 12617810068)) (lf 16174948559) (lf 1071986469458690250)) (node (node (lf 6375596055) (lf 3391869) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 14564270233) (lf 132507192090831))) (node (node (node (lf 581639) (lf 2040049) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 10200743953) (lf 26940786663461) (lf 26940786663461)) (lf 98530627489893313900199942) (lf 1826977)) (node (node (lf 10134659219) (lf 3244331) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 1071984270166999238)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (node (lf 450601) (lf 139653681234026) (lf 450601) (lf 450601)) (lf 51132995625029) (lf 62129722662989)) (node (node (lf 2214830105) (lf 1089553) (lf 2214830105) (lf 2214830105)) (lf 69823216672799) (lf 122610245001371) (lf 8855513644349823500462))) (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 15301640209) (lf 58827831861283) (lf 58827831861283)) (lf 8486466157489704943750) (lf 7181459491)) (node (node (lf 14295408787) (lf 3350935) (lf 14295408787) (lf 14295408787)) (node (lf 7583703081) (lf 116561655005256) (lf 7583703081) (lf 7583703081)) (lf 15906480325) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 3359083) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 990910679573102740) (lf 139104396091621)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 1441185969645944864) (lf 12839492372788972978204) (lf 16175177905))) (node (node (node (lf 647199) (lf 3522835) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 102264782405656) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 1603340847750594596)) (node (node (lf 118207768879251) (lf 3408201) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499315) (lf 136353669906516) (lf 1499315) (lf 1499315)) (lf 14966989007) (lf 61030211084363)) (node (node (lf 14832345243) (lf 3391859) (lf 14832345243) (lf 14832345243)) (lf 855787295844221098) (lf 119311441764553) (lf 62129856929871)) (node (node (lf 125905692565667) (lf 1105937) (lf 125905692565667) (lf 125905692565667)) (lf 55530236715075) (lf 139103053717661) (lf 68726792364093))))) (node (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 11275395112) (lf 15369347237) (lf 15369347237)) (lf 55531042054213) (lf 52232909938719)) (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 125354526933016) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 128108474425541)) (node (node (lf 118208171532435) (lf 3195211) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (lf 16040714439) (lf 61030076801067)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 14564384921) (lf 69826572574799))) (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 15436144742) (lf 127005875314855) (lf 127005875314855)) (lf 8412670170696942895236) (lf 122610245099727)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 1612349146651181126)) (node (node (lf 720660063086346376) (lf 3408215) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 1941613)) (node (node (lf 12819112095) (lf 3539325) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 52233044189267) (lf 140203907735759))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 12215001142) (lf 128104447385737) (lf 128104447385737)) (lf 127007083520195) (lf 1777873)) (node (node (lf 801725406134829203) (lf 3277107) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (lf 6241787981) (lf 132506789404901)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120623129) (lf 139654620758136) (lf 8120623129) (lf 8120623129)) (lf 1531270608053633044) (lf 68726792429613)) (node (node (lf 10805813401) (lf 12214255621) (lf 10805813401) (lf 10805813401)) (lf 140200551866527) (lf 120960977551514) (lf 62129856946257))) (node (node (node (lf 1417361) (lf 3195149) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 15704662122) (lf 102815948431523) (lf 102815948431523)) (lf 12101424440460528091144) (lf 15772475619)) (node (node (lf 7822122132367603810436) (lf 3391811) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 797232803100295312) (lf 128656283091016) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 1540282755446358038) (lf 139104127590605)) (node (node (lf 12013854883) (lf 15704342533) (lf 12013854883) (lf 12013854883)) (lf 5033746499) (lf 121510733455565) (lf 811091)))) (node (node (node (node (lf 1204357) (lf 16980353213) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342723) (lf 69825364418591)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 136349643374616) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 7895918115861830975622) (lf 3375437) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685041829) (lf 138552827412566) (lf 12685041829) (lf 12685041829)) (lf 62127843434569) (lf 13355929156955920744490)) (node (node (lf 2214846491) (lf 3449251) (lf 2214846491) (lf 2214846491)) (lf 68723570860061) (lf 14564368585) (lf 61030076833839))) (node (node (node (lf 1220741) (lf 2089213) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 16107233392) (lf 127005875364007) (lf 127005875364007)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3211559) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 972865490711134344) (lf 3539287) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 131956831289446) (lf 105015642742935) (lf 105015642742935)) (lf 5704933395) (lf 62129722712109)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 8523341879) (lf 52232909840411) (lf 131407411994799))) (node (node (node (lf 6198790635083801870468) (lf 3326211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 13422960712) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315628109) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 3457381) (lf 120407194837147) (lf 120407194837147)) (lf 8120508441) (lf 119311307415701) (lf 132507057873101)) (node (node (lf 2885984291) (lf 13422362629) (lf 2885984291) (lf 2885984291)) (lf 1144019321196298414) (lf 68725718605909) (lf 13577312605488510795824))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 16644186232) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142137864) (lf 15772442787)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (lf 6375989323) (lf 9150666052579048063176)) (node (node (lf 4093878293) (lf 3375473) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 122609976533143) (lf 8855504637150434525356)) (node (node (lf 1351717) (lf 16643981317) (lf 1351717) (lf 1351717)) (lf 15235326147) (lf 139103053766813) (lf 1859763)))) (node (node (node (node (lf 1335431) (lf 210015244632158) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 14228185172) (lf 56628540203047) (lf 56628540203047)) (lf 125907840311491) (lf 14967070927)) (node (node (lf 1187857) (lf 3490079) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 102265856147496) (lf 15906218155) (lf 15906218155)) (lf 58829979639883) (lf 1062977070778040516)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (node (lf 12617924756) (lf 128657491050586) (lf 12617924756) (lf 12617924756)) (lf 14027448525) (lf 131407411962059)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 12685107357) (lf 119311307448473) (lf 69826438291503))) (node (node (node (lf 73735) (lf 16980582641) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 16912539772) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56630687899719) (lf 1827037)) (node (node (lf 3422773267) (lf 3424553) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 50029859676187) (lf 3178845) (lf 50029859676187) (lf 50029859676187)) (node (lf 100617260679318) (lf 131957099724906) (lf 100617260679318) (lf 100617260679318)) (lf 6107586627) (lf 68726792478797)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 12765570287405265141786) (lf 140203773452463))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 32438747504683) (lf 14362484822) (lf 32438747504683) (lf 32438747504683)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703087) (lf 136351925076026) (lf 7583703087) (lf 7583703087)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3424615) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 120960776315028) (lf 130307900350637)) (node (node (lf 3422871587) (lf 14362001413) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 68725718556749) (lf 16175194345))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 17046839422) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614601) (lf 55531981545509)) (node (node (lf 84022336846697872777953286) (lf 3227975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 126458065109076) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 9150666052579047833768)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 999917878962077846) (lf 1957999)) (node (node (lf 11342749859) (lf 17046683653) (lf 11342749859) (lf 11342749859)) (lf 1017924579749298371) (lf 16980353229) (lf 16712016089)))) (node (node (node (node (lf 1597603) (lf 1720444884026638398) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 14630838362) (lf 100616656707747) (lf 100616656707747)) (lf 125908377215173) (lf 17114587351)) (node (node (lf 663569) (lf 3244321) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 119858042454056) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703115) (lf 1062977070777794724)) (node (node (lf 119307280507029) (lf 3473749) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (lf 14027432137) (lf 1071986469458690218)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 16980091053) (lf 16711884953) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 139654890193136) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 10201735192) (lf 3288670247) (lf 3288670247)) (lf 98531217785703672605851654) (lf 1810649)) (node (node (lf 10403094675) (lf 3309867) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 1071984270166999206)) (node (node (lf 32437673615379) (lf 3162463) (lf 32437673615379) (lf 32437673615379)) (node (lf 450585) (lf 136355548954736) (lf 450585) (lf 450585)) (lf 51132995624981) (lf 62129722662957)) (node (node (lf 10625473221738958618640) (lf 1187973) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309487) (lf 122060556427466) (lf 9372026984762365821102))) (node (node (node (lf 630813) (lf 3178761) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 15302008932) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 15504023779)) (node (node (lf 10537345173) (lf 3440961) (lf 10537345173) (lf 10537345173)) (node (lf 97318524526761) (lf 117661166649416) (lf 97318524526761) (lf 97318524526761)) (lf 15906611405) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 3391851) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 1761367) (lf 132507057823949)) (node (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 14832853205) (lf 16175145169))) (node (node (node (lf 647215) (lf 3178773) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 109961363914776) (lf 3288703019) (lf 3288703019)) (lf 128107668906181) (lf 1603336999258325028)) (node (node (lf 100615985504407) (lf 3424585) (lf 100615985504407) (lf 100615985504407)) (node (lf 1532083) (lf 138552693194836) (lf 1532083) (lf 1532083)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 10805813397) (lf 3424627) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 136903762043093) (lf 62129856929839)) (node (node (lf 15369281699) (lf 1187975) (lf 15369281699) (lf 15369281699)) (lf 55530505150531) (lf 9298154428528259072156) (lf 208915598770268))))) (node (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 12214255623) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 126454038577176) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 128108474425509)) (node (node (lf 118209782145171) (lf 3244363) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 128657222615126) (lf 12282388627) (lf 12282388627)) (lf 16040845519) (lf 13355938164705535475786)) (node (node (lf 14832607389) (lf 3375481) (lf 14832607389) (lf 14832607389)) (lf 4094124061) (lf 136903762043081) (lf 69826572574767))) (node (node (node (lf 303109) (lf 140203706269886) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 15704342535) (lf 100617059360931) (lf 100617059360931)) (lf 8412670172895966150788) (lf 140202699612375)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 136350717116456) (lf 3288719403) (lf 3288719403)) (lf 129206375243971) (lf 1612349146651181094)) (node (node (lf 7969714099905612644488) (lf 3424599) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579116744491030) (lf 138553766936676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5839167571) (lf 62129722712165)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 4228341791) (lf 52233044189259) (lf 140203907735727))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 792726454291169416) (lf 12482723857) (lf 792726454291169416) (lf 792726454291169416)) (lf 118211393167559) (lf 1777825)) (node (node (lf 1220629) (lf 3309875) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 136904835916005)) (node (node (lf 10404368998033204142098) (lf 3375461) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 335897) (lf 139654889193596) (lf 335897) (lf 335897)) (lf 12544200348022960848916) (lf 110016382146554406048989228)) (node (node (lf 725166411895472272) (lf 12214902838) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551833775) (lf 122060489179290) (lf 62129856946225))) (node (node (node (lf 1679505) (lf 3244301) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 16107044881) (lf 129204227498147) (lf 129204227498147)) (lf 12101424440460528091144) (lf 15504007363)) (node (node (lf 1237015) (lf 3424579) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 131954818023496) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 105016045559987) (lf 1540278906820018198) (lf 139104127590573)) (node (node (lf 15235080355) (lf 15704563818) (lf 15235080355) (lf 15235080355)) (lf 97322144410151951708749891) (lf 139103053766869) (lf 811059)))) (node (node (node (node (lf 1335429) (lf 139104060407996) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 13422362631) (lf 56628540153895) (lf 56628540153895)) (lf 117111478853827) (lf 12913148743045081579550)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 138548666662936) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 130307766132901)) (node (node (lf 7896026202252887867526) (lf 3178833) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685041813) (lf 139652339056726) (lf 12685041813) (lf 12685041813)) (lf 62127843418185) (lf 13355938164155175485482)) (node (node (lf 2214846487) (lf 3473785) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 16711885013) (lf 69826438324303))) (node (node (node (lf 1351813) (lf 17114800369) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 16643981319) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56629748359235) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3227943) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 131407277777123)) (node (node (lf 972865490711117960) (lf 3359067) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 855784546461073558) (lf 136354877866086) (lf 855784546461073558) (lf 855784546461073558)) (lf 6107619411) (lf 68726792478821)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 12765570287955625001034) (lf 140203773485263))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 14227767313) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 10182728842672787832836) (lf 3178809) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 100344827939109294114947140) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 3506533) (lf 102814874558611) (lf 102814874558611)) (lf 1405189058061467672) (lf 121510330671253) (lf 132507057873069)) (node (node (lf 3422855203) (lf 13422862408) (lf 3422855203) (lf 3422855203)) (lf 1144019321196298398) (lf 51133398294557) (lf 1657386792661942320))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 16912449553) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614661) (lf 8634112179769926238370)) (node (node (lf 47830836371475) (lf 3293509) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (lf 7449731147) (lf 9150666052579048063144)) (node (node (lf 6241361941) (lf 3408241) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 122060287959238) (lf 9298240007368015970476)) (node (node (lf 55528088969251) (lf 16644087928) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 14832804045) (lf 1851570)))) (node (node (node (node (lf 1597575) (lf 210015244632126) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 14362001415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377182403) (lf 17114587355)) (node (node (lf 139273) (lf 3522847) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 109962437656616) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 1062977070778040484)) (node (node (lf 13745439023113) (lf 3375445) (lf 13745439023113) (lf 13745439023113)) (node (lf 11946721428) (lf 131956025983066) (lf 11946721428) (lf 11946721428)) (lf 14027448521) (lf 131407411962027)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (lf 16980091067) (lf 136903762026649) (lf 110620845065368920025317422))) (node (node (node (lf 188423) (lf 2072825) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 17046683655) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687883331) (lf 1827033)) (node (node (lf 5570256915) (lf 3162411) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (lf 1053962173398221003) (lf 128108608413863)) (node (node (lf 32437539397651) (lf 3195229) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465886920854) (lf 136355146301546) (lf 104465886920854) (lf 104465886920854)) (lf 6107586579) (lf 68726792478765)) (node (node (lf 2214846493) (lf 1089543) (lf 2214846493) (lf 2214846493)) (lf 69823216705567) (lf 122610379350219) (lf 9372026984762366017742))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 14630469649) (lf 58827831877675) (lf 58827831877675)) (lf 8486430125394151096454) (lf 6913024067)) (node (node (lf 10537312403) (lf 3440955) (lf 10537312403) (lf 10537312403)) (node (lf 62125695672361) (lf 138550948364346) (lf 62125695672361) (lf 62125695672361)) (lf 14027432133) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 3457383) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 118761551593620) (lf 139104127639757)) (node (node (lf 3422904355) (lf 14362386518) (lf 3422904355) (lf 3422904355)) (lf 516145) (lf 68725718556701) (lf 16175177961))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 92369177608216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 87421443301523) (lf 3342663) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 128657088397396) (lf 3959840787) (lf 3959840787)) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 10537361557) (lf 3506545) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 122060220711062) (lf 62129856929895)) (node (node (lf 125905424130211) (lf 17046741118) (lf 125905424130211) (lf 125905424130211)) (lf 1613893) (lf 16980353181) (lf 16712007896)))) (node (node (node (node (lf 873787397950718084) (lf 17114718431) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 125908377247941) (lf 14967038111)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 125355600674856) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 1892455)) (node (node (lf 119307280507017) (lf 3490133) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691405351) (lf 126459138850916) (lf 3691405351) (lf 3691405351)) (lf 132505178579145) (lf 1071986469458493610)) (node (node (lf 86441664369572614550798358) (lf 3441021) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16980091037) (lf 136903761928345) (lf 140203907735783))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 11274616849) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98531217821735768159698950) (lf 14832836769)) (node (node (lf 10403111059) (lf 3162419) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (lf 6241755211) (lf 1044962122311188646)) (node (node (lf 50029859659795) (lf 3277151) (lf 50029859659795) (lf 50029859659795)) (node (lf 991287) (lf 138554572243056) (lf 991287) (lf 991287)) (lf 51132995510293) (lf 68727060930637)) (node (node (lf 88521357631641) (lf 10201636888) (lf 88521357631641) (lf 88521357631641)) (lf 105015911309471) (lf 999920078253801626) (lf 9372026984762097385646))) (node (node (node (lf 630829) (lf 3211529) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 15435874321) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453701) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3522881) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 119860189937736) (lf 132503030849709) (lf 132503030849709)) (lf 8707854109071898132676) (lf 136904835899593)) (node (node (lf 981871590655615122) (lf 3441003) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 52232641470535) (lf 132507057823917)) (node (node (lf 12013838499) (lf 15301910628) (lf 12013838499) (lf 12013838499)) (lf 4765294659) (lf 14832853197) (lf 16175145137))) (node (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 119310502109321) (lf 13134568224772871192612)) (node (node (lf 118208171548823) (lf 3457353) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466531) (lf 139652204838996) (lf 1466531) (lf 1466531)) (lf 14966972619) (lf 59930565173323)) (node (node (lf 12684894365) (lf 3473779) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 119311441764505) (lf 69826572574823)) (node (node (lf 11611218085) (lf 10200743943) (lf 11611218085) (lf 11611218085)) (lf 55531042021443) (lf 1826911) (lf 208915598770236))))) (node (node (node (node (node (lf 548899) (lf 16980484317) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 12214919222) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 69825364451359)) (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 130307497681093)) (node (node (lf 118209782210711) (lf 3293515) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (lf 8781650092566125297862) (lf 13355938164705535475754)) (node (node (lf 8117414157133615939732) (lf 3408249) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107771) (lf 119311441666201) (lf 69826438324327))) (node (node (node (lf 565253) (lf 17114833145) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 15704580202) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172896167501956) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3326245) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 138549740404776) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 1612345298024710182)) (node (node (lf 972865490711134356) (lf 3473751) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841255) (lf 139653278580836) (lf 105015642841255) (lf 105015642841255)) (lf 6107603027) (lf 68727060930667)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 51133398278219) (lf 140203773485287))) (node (node (node (lf 79790579942186610048679940) (lf 3260675) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044931881915957412) (lf 12483436602) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 127007486189767) (lf 999920078052524192)) (node (node (lf 46730922074131) (lf 3326259) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 128108608659657)) (node (node (lf 87421711769747) (lf 3391845) (lf 87421711769747) (lf 87421711769747)) (lf 991273) (lf 1531274456545656852) (lf 110016824881924623630434348)) (node (node (lf 1335331) (lf 12482723845) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 1810525) (lf 1657386792662171728))) (node (node (node (lf 1286277) (lf 3260685) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 16107315312) (lf 129205167038635) (lf 129205167038635)) (lf 1477220814650114056) (lf 15504007331)) (node (node (lf 47830433718291) (lf 3457347) (lf 47830433718291) (lf 47830433718291)) (node (lf 1080961229026295952) (lf 136352864600136) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7449747535) (lf 132506789159081)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 105016045559979) (lf 1540282755446259734) (lf 9298240007368016167116)) (node (node (lf 15235113123) (lf 16107044869) (lf 15235113123) (lf 15235113123)) (lf 13356277955) (lf 121510733455517) (lf 679987)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 13422878792) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 12913288357382577569822)) (node (node (lf 1695919) (lf 3293467) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 7896026205551422750854) (lf 3211601) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684927125) (lf 125358956118106) (lf 12684927125) (lf 12684927125)) (lf 12396576851988690042896) (lf 131407546245323)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 14564368537) (lf 69826438324271))) (node (node (node (lf 1613957) (lf 2089209) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 16644104312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 3422740499) (lf 3309863) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 128108608643271)) (node (node (lf 1269787) (lf 3391835) (lf 1269787) (lf 1269787)) (node (lf 104465887019174) (lf 138553901154406) (lf 104465887019174) (lf 104465887019174)) (lf 5839151171) (lf 59930565189709)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 12765570287955625000986) (lf 140203773485231))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 14228267092) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 86321931657363) (lf 3227961) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719401) (lf 128655343566906) (lf 3288719401) (lf 3288719401)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3359079) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 120960776315076) (lf 139104127639781)) (node (node (lf 6644080675) (lf 14227767301) (lf 6644080675) (lf 6644080675)) (lf 1144019321196232862) (lf 68725718605901) (lf 1657386792527724592))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 16912621692) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 1876069)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405347) (lf 119860995244116) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 8855486620552901755048)) (node (node (lf 6241624093) (lf 3441009) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 122060287959190) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 16912449541) (lf 55528357437477) (lf 55528357437477)) (lf 15235342531) (lf 16980353237) (lf 2039929)))) (node (node (node (node (lf 1335443) (lf 210015244501054) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 14362402902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 14967070879)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 116559507521576) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 1044961022799544484)) (node (node (lf 1677910025) (lf 3391829) (lf 1677910025) (lf 1677910025)) (node (lf 103366039732372) (lf 136354072559706) (lf 103366039732372) (lf 103366039732372)) (lf 132505178595529) (lf 129207851638955)) (node (node (lf 4228112407) (lf 3375485) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 16711885001) (lf 132507192090855))) (node (node (node (lf 319495) (lf 2072817) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 17046757502) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 1827025)) (node (node (lf 82814444134824463330082835) (lf 3195179) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 131407143297191)) (node (node (lf 50029725442067) (lf 3277149) (lf 50029725442067) (lf 50029725442067)) (node (lf 855784546461073558) (lf 138554169589866) (lf 855784546461073558) (lf 855784546461073558)) (lf 1744981) (lf 68727060930661)) (node (node (lf 2214846489) (lf 1187845) (lf 2214846489) (lf 2214846489)) (lf 69823216672815) (lf 121510733373595) (lf 9372026984762366017710))) (node (node (node (lf 368645) (lf 3547567) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 14630920282) (lf 58827831894059) (lf 58827831894059)) (lf 8486466157489772093574) (lf 6913024035)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703085) (lf 139650460008506) (lf 7583703085) (lf 7583703085)) (lf 14832738501) (lf 136905372803301)) (node (node (lf 120409073901723) (lf 3506535) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115755) (lf 120960574849172) (lf 139104127639725)) (node (node (lf 6644129827) (lf 14630469637) (lf 6644129827) (lf 6644129827)) (lf 499761) (lf 12839352759550854397980) (lf 16175177937))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 100065759117336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147913) (lf 1603340847750594628)) (node (node (lf 100615582834835) (lf 3375433) (lf 100615582834835) (lf 100615582834835)) (node (lf 11289668611578869858322) (lf 131955623329876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 14027448519) (lf 1925227)) (node (node (lf 12684861595) (lf 3359091) (lf 12684861595) (lf 12684861595)) (lf 102816351084699) (lf 14564384981) (lf 69826572574827)) (node (node (lf 11611185315) (lf 1187847) (lf 11611185315) (lf 11611185315)) (lf 46734143692867) (lf 139103053717709) (lf 2072701)))) (node (node (node (node (lf 1089541) (lf 17114718399) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 15301927012) (lf 100617059377319) (lf 100617059377319)) (lf 7822338331541218279556) (lf 17114587343)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 126455112319016) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 61029808365607)) (node (node (lf 88520954912905) (lf 3539285) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228309031) (lf 128658162139236) (lf 4228309031) (lf 4228309031)) (lf 16174948557) (lf 1062978719843958954)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 1135011022429847708) (lf 9150562459341049888920) (lf 132507192058063))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 11275477032) (lf 128104447402149) (lf 128104447402149)) (lf 113812943986883) (lf 1810641)) (node (node (lf 12013723795) (lf 3195187) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 138550679928886) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 3318163) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691323417) (lf 139654083887216) (lf 3691323417) (lf 3691323417)) (lf 1531274456545771588) (lf 68727060930605)) (node (node (lf 10805829789) (lf 11274616837) (lf 10805829789) (lf 10805829789)) (lf 140200551866551) (lf 122060556427418) (lf 9372022478413690945710))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 15436226662) (lf 102816082665643) (lf 102816082665643)) (lf 44535120437257) (lf 15369789635)) (node (node (lf 14295441557) (lf 3547567) (lf 14295441557) (lf 14295441557)) (node (lf 132503030849705) (lf 125357748158536) (lf 132503030849705) (lf 132503030849705)) (lf 1695823) (lf 136904835899561)) (node (node (lf 981886983952629915) (lf 3457387) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455803985946) (lf 52232641372183) (lf 139104396091597)) (node (node (lf 15235063971) (lf 15435874309) (lf 15235063971) (lf 15235063971)) (lf 5033730115) (lf 16980353243) (lf 132506789224625))) (node (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 117657945423896) (lf 4094009387) (lf 4094009387)) (lf 128106595131529) (lf 1603340847750348836)) (node (node (lf 118209782161559) (lf 3490121) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466515) (lf 119861129461846) (lf 1466515) (lf 1466515)) (lf 16040714443) (lf 59930565173291)) (node (node (lf 14832378013) (lf 3506547) (lf 14832378013) (lf 14832378013)) (lf 846779546229620890) (lf 14564384969) (lf 62129856897103)) (node (node (lf 125905692598437) (lf 10201653272) (lf 125905692598437) (lf 125905692598437)) (lf 46734412161093) (lf 52232909938767) (lf 208915598639164))))))
set_option maxRecDepth 524288 in
private def p2477891 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ac4a38675147e25e448b81eb14c6293c672840314961664677c34b147533b61c18cd0928f251c5294ceb8e4a33a641b8a6699a31cb43fe4947928e298c3268cd114de1cb42bb8a4f199215fc5254cd1928e298c2bb864d149e20dc533857f19a1339e17e82ff00393356326872f080a19da419c94714c6193466a86770e5a1c94537883314cd3396326852517a2150c66ec0c50629335666e8b8b8b2e292a33ac1eb0142027466a8a5f0cea29ac369824e8ceb335452f894703d6298c050809d0cea2e2c1274ce38c9a338639286769717193436786770e4a299a33accd514be07ac53180a1013a19d45218223048921064ca88409087210c1fe8b8a90df21bc03e46758cea297c4a3864d19c21b545258cc9149e163c1a18a3a99c307ac050809d049d336e075856499ab298c3268cd514ce1c943ba894703d6028404e867719b629ac3f8898510b2253c3528cdf840e091266dccdb14963376201858d149d336e050809d0dd2093a66ac1eb19aa298a66cc70d0e0e12fc24b4cd78f0e321266ac64d01420274122824f040e1fcc53587f1130a21644a786a50f0e20c45394cd3840e1a92668ca4b199f1c946644ccd8daa1ae2430c86100bd332e1268223148533262018676998f100c662cca10ced20fe5f68676907b20fc41e4cc388661582660c727197f1fec65ecc99133132ee201867717d614fa4b3c07d0f2a21d449f89669973095412c85af0b5a04e40a08495091e2dea480c993120132de1f484cf084932d63ff899710b226945b540bf817e0422659c223049932c63d082270d7532462288c90995f135c20f4cad8b022c02655c5970b022b6a654c4d70849329e32d8696970f17ac5c34ca5888e1ae2651c5fd18e532865cd87f0993f08641254c9d84360cca64dc9cf1812245c64cc84f192f261c3f84c959356324e61387f091fb25cc47e4be597ca1fc2429c8fd10a626343f84c918f3e1ae2647c7230d25323611483329917106c2ac4c8993c61cb44ed4c8797d2261a642c3ab1029320e20d85549903198c35c4c7f840e0cca63ec7fb18f72f844cb4c798b121fd263bc12b18eb18e42b74c738756205a638cbcb0ac124964c5892498df269c4904c6d8b361fd2635cbbd128931a663489de9297252c40a8853135931a65ea89da98cf080436d869498cb194c631c4330d45318632e87ec98bf080436d865d0e921a52618c4e5186124ee4c9893a90ef2504426c07d109a21da62ec7eb0e35316e1f3845498b31e444094c57891a16c262ac1590701314e3ad807098a31d243f048b3931622ca627cbe11289313616283ce9897269442c89450cf531265f68bba97ab009c0128bd4988f106c34947618ebe1d82622cb5d1231310e3be8c418c961a8a61fc64b0d4d30f6325877d0d4930ee11186ba98730c041df837a986f112435c4c3584462efa619c2c5012130c62738812985f18442b74c2d9336251a3b0c76100e130ae22485728d571e1c3554c29882e153a613c851131122264c98888984b1ba43fa4c23835e0f42610c81709e6205260fc2fb06f5222e4ca888a983b1cdc5dc4c1b97c6205a60cc56109e2204a60bc783102530564c2860110b2269440b4c13872a0dea608c3010661302601380231811303e10086e10d2930364c689550d49302e20e8070981314942a14c0785f20cc2602c3870ffd300e31184ad0b89300630885be97ff10442a74bfd8eca01c25fdc5fd10252fe6227857497ef1ffc5fac98717e7266c4cc4bc3804e008c5e14bf18b021fd25f3c57717cd2fbe3138574865b0be4196491d8bb616fa42ac85512392fb62a18beb929625cc48d4be99336245a5f3c61b0add2f9640a8be3930a2f864d389a497bf1a8c5eecbbd13092f6e4c4898b12dd2f66312857497af10c43514bd58c9619ea5e9c8fd12e62632456c9831159234642c88d097a30bac3f44bc188922f025e7c41b091523fe42a88fe979b10dc2b084f30d452f2e492898b135523ce4c188f2979310cc2334bc78a5a17fc21b8560978b10a43514bc38a4e150a5e0c5790ae12efe17c8332977b269c4a74bbb880619ea5dcc64b0cf12ede29387e8976b15ec2b742a5854a096a5d9c6970d2a13643ae807097631a5c34a84d9083d2e962818ba4975f1ecc2818090975b09bc3904bab8c9a1c943834ba98c9a1cb43824ba7932e25664d38958974b0b240484ba38cce00725d0c4d3052601c25cfc36d0b7d2e7633087ec9737251c4cd898696cb03c40778b6492ab25cc4aa4b99818a15025cbc3c30c5e20925cac1590b7d2e4e21485069723214c4a54b8f880614fa5c4cb8912412e3633187ec971721040044b8990b224525c3c5e900e12e161cc8b7297071c6c390829f09a601c2437c86f10c7017c421886297031dd4352483d907a00225bfc669095e1c7a5bec6690cd600725bdc00900be20f44c988609193269c4644b7596ea21b25bcc92110b22dde4c287f096eb264c4864b738eae1d540384b71895a2dbe31485ba96db1fac5ab4b6b876220525b4c4490ad92d9e21f84a907e52d96108821316c7002403e8841132a21ba5b0c86f00f92d7e3fd8b5d90a226725adc3eb07d21c625acc0ff0ae12d5e11186bc96ab03642aa4b5383e60c525a8c0df0aa92d3e1008696969b0c4419e820116970d1c5484b498676290a5a3c02b017605d40ad807f00e1) (q (ReplayFast.packedGroup 6 0x15bc07f8dcb869228ea6dbc08100c626ec4fd8db69b93176c0304dc78ca61e1c6994dc58c7615ba6e1c98b135620526e0c9550d4536fe00c80bd19f936f651d80ff148536ee38b83809b731df43bb8a5f0cc6298a6dbc1e716fa09ca6dac0c102b536ce32d8dae9b63006422781090ae936be17c87ec9b5b192c39b8cc89b57296c39b87fa9b531dcc38d4da78806151a673c9bb13f6339c3f649898fe226244c589ab190936962018a5a99d319245d18ce914bd21661d0881486b3177c030c09f013a018403285c714ae18ec42c85fb105620d4405880714e629ac1ac8a53069228ec19e8d1d025a348c52148598bde21626d1c4331b4315843518d9f92aa249a6cec0a3013a27ec04184890916103422c4d9b97c6204a6ccca5f0f0e298a694ca3f0dd2122242cc85914b618ec52b86330b8e29bc68c8a670e6e1fec4ce898b12a63664535882f1a5229cc529856d0fea10a46218a5f0da628fc1a28d679ace28ea6ccc85914b618ec68c8a6714de171c6bac737197d346641c8a6b1a8a34626a6c0a301421c8c39687e10f2e298a694c52d14de296c0318065107220bc533877114e61cdc30087fb132e269c49689a50b5a204c684848d0ee61df46944d41843a1aea674c77d0d452166030806519d217ec42c8d4114e620bc6a44d418c7633a403080650bf629bc42c86330b8e35046a4cd4514d5350641c856d0852299c6a68a471aea299c4cb89a7134a35241d58d409a93299c52183011b22297c6a48c6114c535263be899d1316254c6a44d918602363632d87ec9a9b0e9c6028997134e26946a0c8150efa297c695c6c50fe9216631d806100ca33a42fd885914e620bc6c6485994ae33a42e38d2b0706294c300880f0a5a29bc03180610ffe26744cb898b134e262449689a50b5e204c09787f114d620e4533839f10b20c046a64d2b94a6295c300880f0a5a18ec030806519d217ec53785c71a5626a44cd8999125e16bc0978859180a291c1808d411b1b34645354d418fea0c4434287ec9a57020403f806300c2205c63983a1074e290c523830106f20dec0ae801718c209ca674cd2b19d10d663f886010a5a261c4c489851336262c4d3892f13560d62695c82b106a29ac403880b1b1a18ec52b86330b8e29cc2f78a4f0a4e1fc44c38989130a266c4c589a7125e26ac1ac860114a6350440a83a11a55350604180650eee1df45318a5f0cba1c64258844f0ad934ae03f806107560e9c5218a4706020dec0ae80bd0add0d6669585af102e0bac09783a106b235025e7c0a3013a2f3a4b8c97312e136366c6883514d5363641b8d91100e36326cbc12d1475364604080830cba196c3dc4d8d94ae171c6c68a5f0bde293c2938d911b2b0fd46c9c7f1190e14fa6c8c6930d92363e1a38a3e9b1b20dc04080830d3a20ac3de4d8b85fe1fb26c4c65b04021b2434b4d87874e20526c0c79d0f4e299c53186750e4a36026c2c77d0866360e63888129933298c3928c991b03193433c4d7f8d921a4a6bec3230d5121c6438807c9af710cc2b24d798d861a4a6bbc6db147d332e1a58ccb147d35d66b78a631ae719746b8c2fb0fd935be39387fa9adb00640ac8cfc9ad7120c5254d69974e1c1a427c84f13321fea6b3c09f013a16546ab4d658b8e1ffa68cc33d069234745218a3b01ee037c68c4d6387061ffa6b0cbbd132d357e3e38d5d934a356e4d3896a9ab31ef438c4859948629cc040807f07a231cc4d28859132e1ffc1c18387183e291a6abc0df0259355663d87fe9aa731ec4094d518efa353e64a88129a9b34243be8a63171a297a692c09f013a34926a5c7751a93194c3514d0d885234326a3c0d9062d351604f809d067a0d245218a3b01fe15f40954d439a3e1fb238ac715070135061bd8a469a7f1df4409485192a621444d588129a7b08e43e44d3b8d8a1ef269cc7230ced34de42c89a518e534d62c287f49a67083435248cb9316232a698c9ab1a5f262c4a94d2d935e215429f4d2b925a25dc4d285ad0fd2204c24686490e021dcc38c8a629a53297c5318d278cc61c62692c0ff0255348e03089bb01fe04140714d21867a290a68fc017003219b25c4c5250866100c2b08b890a7d2e8e4fd89bb0cca2e8a68ec09f013a0d2468dc12b1475346604f809d00fe27ec096810a9a2f31bc4c24d1581d6158a689c8591242158a676c2d90f912f465f6867514c619342cb858d1496293c2928bbb128a252442c885112ee26745e88835062633b45374d118ee61f82687c5250a7d34363b986a29a17028404e8cb29a131ddc4094d058bca16ea679cca117752fb6062867517da34146798a6a9a0f14942a04cf394c6193433a8cf29997028404e834319953416531864d1a07328433c4d0184521b0267fc2290d7933ce2c08cf314a52fb65f68a6299fb12cc2e24bed8e5a1c946748a6e91bb33242018bec90af215c46e4cfb8f0e1a8a679c5970b1a292c527852508062fb433e467594c619340f58675109e254464c8a6b19e628fc2cd8345147533e641c8a6699ef31144014cf58b02294a679c0a1013a091412782070dca1b4c5338b8114bd2d765ae894899e30be41884c99993219d2672c4330d4d251e3c386a4922f100433b483387f210ac2334675922e20cc53589470ab619d451f81eb19de027c04e807f13f6037c18a812305fe0be408749179066) (ReplayFast.packedGroup 6 0x22464ca88909217265449a4903932a240a45bc995116d22864ca88a090fb265443e4879932621e245ac993116922a64c988a89107264c44148c79316231a45fc98b117d23a64cd89789183266c46048e7933624ba469c99b11a523164d388c4912b269c44a48df934e24b20cec8df033902de46f80b691af237c46b48bd928622f2435c94310d505c64a1817091cb250c49848e3928624a21f2c97307c91fa64c087e891c325fc3f448c792f61fa2462c9770fd1230e4be87e8899b242c26643e591ce0f92460c8e307c922fe47283e4917b23a41f2489591c20f9217bc8c705ed224e46182f6912322fc17b4879917a0bda43ac8c105ed21ce46282f6833b22540ce486b912606720b8c89102e102de43c80b680fb21d403e486790e601f202fc86b00bd2196432805e9097219c02f400990960022424c8490011211e4238008908b21140044bad8cd62eb26f5c64b1bd52d9601a8b649a8703046a14db1802a36c2704c77518c91aae32986aa9c0301047004cb186063822609c2fb18252ebe3338cb0837701045d74097812e06ea0f8c02503e103ce01a80f2842f00dc10b4215806e085221cc039087110f601c843c887700e421d4409804e1022203c027080d143e04d850e808f0084023451181361442066c023019939fe36e8d349a4b028473f4caf8b123492628c6c318a1316e0208c5a805f00bc6574e838da6342a654c02f195102fe01e80be88b3010422c44538082114a22bc04108ad11560208454884700bc211404f8076013a291c0a30a45038e01580e285c7028417142e781420b9a174c0a105d1071604f81c4809700ec025404d80760132152c27b05492e960208ba4821300f4084410b807a042a086c03d021908ce01f8232845b00fc116410f807a043a20fc02f083d0b9605082e4846300fc1184235807e08d2117c03f045d10960178424884300bc2104427805e109a102c02d040937b62678dec996f00bc65b4e818dbe1fd273fc28d05c939f61808e0c9cf712b42dd4e7988a21b0273bcd5d102939d622e87c69ce712b433187a90e3139c602484889cdf12b4283495f92e6257a736c4490afe1202735c5fd0c8d39a62bf856c9ccf0edc40a4e65809204b2731c7110b8539863008aee92b7266c4ad4e5f84be0b2a72ec4190d35396e0d4837a9cb314b45764e578e961d340384e5584ce0de2436c86d00f9394e25087189ca30a4c1394e4f89ae1a62434c05f127e21a2726c6010a5a1582725c7e30ced39263e48c9312dd391e39186989c8b1c9c3fe4e43885215b2720c3831c2538fe3258af09083210400448ed927e23b271ec5c70b75317662e83789c7711246404e3984da0de2475c99511d538de3928af483c7078c0f083789c6b35743e44e3381d629f2718c049091538be63d87fc9c5b0a3c1bc4e2b8422195c3524e298f0e204a5bacb7500f9389e13783789c4b103c3494e238e4e2bd2710c4410ad9387633c87c90d4a07ac70e4e1f8c4a209270ec2cd19bd386e5ee87f09c33171c6b74e159c2a1a8a6adc7370ff9253e6ad894e9c2f14b45774e158fc61592709c7c90ffa38465f9896c9c1f10643494c5387020de40bb8b828ed31d7462947678ece01bc3b44e0d84460cba705c2ed07620d72704c229066d0f36036806b0ed50f2e1e6808b0795381e21987f11a2e159a702c3b91c07182c40b4cff8cce33fa6e1c7e519ea20524a9cdc312a538061de8ba48bef17e42fb80709bff17cc2fa80709bfb06bc1e74dfb862a0c440c080e29bf30e1c5674bb1976200bc34b4cbb8c9632ea4bcc9790fd137de0fa8694986700fc6194df58a4e2e3a6f9c57b0aa52ede2018bb70cee2e444be4df1835615d26f7c64b0c9a2ca2436c99310d937b61f484b29bd71a8c63586769a9b00ac0c087609333297c1ac8a6f064629ac52d8b7d00c2171c2ed8a4f0a4a1fc46c989870806266c52589990ff61cdc53386cd1a9937a603e80f310e625944434de78a7e2fac33d4de581ca15926f1c3bf066d0c8e1ac83229bc31cb43fd4dd78e461fea191c0610bb60c8a6e8c2d90f9d35ae5238b5f8b8e30124d2c67712932d7c4a449218146027421484331ad50c8e5378a4f16fa375c52f855b014602744fd80830b8e18ec417883914e6299c1918a4b1242296c32587371ba21fec214899d0906262c1fa89490ced248636e848b0912103c22c43239bae297c5398a670efa2df429285c70866374452d8323134e265c6b78c0514c635cc52343239242253c4d285650d522054072820706460e841d38a43148e0c0419b4c51814602843cb8c509bbf165c3fa49199316246429f4dd79bae377631d87f49bab1cdc6ea4ddb988a14fa6ecc98b1231375e0308b7d0b8e1b1436586d114b6299c525835914de1cdc2ed8a4f0a4a37562018dd38a7e2d7c48c484f8f8e213c4b64dcd86021fb26e0c98b12912df603085df16f933d66e089ac96fb2df46e68cf514d5348e38b85c496fb18cc5298dcd14d615b45be8a4314de171c41c882f14ce29cc1d58d23102a26a44cd89991ade1fec6028a630e6e291c6b98a5a9a47299c3be8db914be113c6734b7d94a6373453580610c66176c2c0856f0ada041469189bb13f60be418a87f50fda2e8c5be83ef0d0a077c3364dd18e6e310c6b087fa91f7262c47d4dcd94a637346904dcf8af22da26e6c6330c76))) (q (q (ReplayFast.packedGroup 6 0x268a7dfc85511c13ef62928a969f7711bc1f384209f73176c2a9487790ee18327dbc3ed09f6114a7c6cd2f124a3e327dac8131a121df45944fb3921a143a7d8c61d0c323b927d7cce31f5b313c6844fab86a620527d4cb9111853e9e04d80990f993e961d98fa38f0a20525fec76317f93e866e086789f3f0ffc2304f9d8bde154a7cdc039006a15927ccc65311d13e5e287805f12253e562d985ad028204e42e48b7a986f196c61b4f938afe3e462f78f149f1f162c2ed8f1496d315fc5b44f8d88663e2e35187e30ac13e261c587fe9e6f0c0c79b4f8787123e1639f87fc9a7b30f439b8d3d17713e0e17a835c9f03161c7654f7f8cae08243524f7d8a9e3dee1f48f79899e10827bbcee91619393e32e8e4f0cba1a6434a87d30db22d6c20f4f7587ea3dce293853e9ee310ac7b04f6f8af2153a7b6c65b0de53dae2be85529ed317942a94f3b9e76025a37fc1d70dfd3d9e2ce898a9ecb133c2e14f638d2a1a6436e841e99eb1e442188cf518b13d86297856085ab0b5439f87c89ebf03947744f5d88523d6e2928560933716744cd4f5981fe16240954bc58c922f127abc0a906c53d5650b85c29ea7164478a4f3d9e7a16ea7a8c7490d253d3e4208f289e9b0c143f64f4b966a19345914f498a1a1ca43e34f4786063d1633587ec9e870c0c5ce4f418b5e12f42d94f3f808a119a79ec1a90b853cee433889c9e7308ac3604f37844a0cba79acb1d19022c7a799c005087930de3638c369e631d3c4064f2f8e9e1a62796c2510e353cae1c487fd05020d6a758c7851d613ca61da83b316c126063a189809e4f2bcc3be8af69e4b064405681449e47175c42589369e43004c4974f1f802625da058c5670ac202c40794f1d96ba1ff278dc0a70a62158a78cc78716591bfe37f825c9e2f106c34d4f158836153a789c531015a158a788c4150a9d3c3e44681449e1b16247654f0b92aa230a60cc609183113c627885609e1318246388c589e0f100c2334f058d9a30da781c6510c9e2102780c5290a56210277fc1e104e13bf62928b0c9df70e8c5604ef9918a251433c4ef7845211447724ef5825e16fa779c383025e0d72778c4030cfd3bbe5908777163d3bb610389469dd719ac132871a9dd314942b14ee78a4a231a772c015002200fa771c707097e1c32770c65d0ea61a6276fc65b0d861a5276ec4fd1bd93b6e32784989db3195c5b14ed78b923a8a76ac7970d713b4e3be8b6a9da314a4295883c9d9f14d442247478e8e017c4b14ecd94ba28844374ecb81fe15ba764c20b04122d8a763c0ff06613b1629a8533027e2d8a761c2d90f993b0648088609d7f14946c24ebd9796204a75dc6531b453ae632987871d6f23a44d488129d6b196c36286b89d6710541f94eb185a21f32757c3b5076621ba756c7eb06613aae0a08b7a94af295c00a8011002624a274ece9d02853aa60168ea791d226a2752c03909d210ec00488f49d47101429f4ea1908a241274fc64b16213a764458b609d3714b42b14e9984c21c7274bc62d0c5e005274aca2f07de15c2749c26f18a52fd65fa8cd09d233a44548834b14ed3a461a1834114e93a3e55c872d15693a363b480711d17107434c4e8985860b1c0f44e87844e1b02742c26f1cae1c6a692ce570e3128de04784fd0e42260c1384a338d9a1ae2517c041007a15c2515c50108b1251e32989469407280c513c3a7102d284e5098a2396721cb45934a1f96722cfc5988a1b8eea1c1250bc1a902b5284e59c89fb164d283e5f68a5a941737bc503c72d0ced280e6398aaa93ff259449889fb8c9a19da4ecc9d916661cb4590402d8762205a015c02d00560c524fcc66b13eb0bf43f649f18fa61f5438c49ed8cd21fb24f4c40d0905279633286b893c30bf43f681df0621013e04e804e93bb2774548833b14e927761a2833914ed27663938737163d27560ad85c293a319a4335801c939b15540c1854e9393041419849c587d210444dc49b5802e0bfc4da49c180da056a4dec02d00560c624ddc041007e1b024dcc71913061dc24dac0d913670c54189829b0409269e2c8899b8da21fd24cac4af07e5264e2c8898b8dba1fd24c1c71905261c824c0c1ef177100764f4801c92ff27544c1497d93a226024bdc9c512fd25e64f8897c92ef27b44bd497393ea25e24b2c9e512ed250e4e68972927f26f44b2493593c2250a498c9dd127d24be4e08934925b2724498492993b224ba46cc9bb125900ee4dc8928805300a401d4031936a00c200fc01f11b1024615b8d24809f00a4027404b8052012a026c0290099011e04a8033008d005600a80908027004c04840118022024200eca2b0039260e50b801c9303284c00e497f940e00724beca33003925ee517801c92f328dc00e4977944e00724b9ca0f003925964ff801c9287288c00e493f943e007249aca03003924c6505801c925f286c00e492d93f60072494c9f90039021e043801c810b021400e40418082007201fc03f003900ee01d801c806300c400e48d993660072044c089003900f601e801c85ef236417b405f91b2017a004c8d90011229e46c88a691632364458407d927e01f2424c93f1091241e49f8906911f24fc447486792ca219a425c9651095211e4b2884690eb260c43a484593062112467c983119d228e4c188a2910b260c442487f930621fa42fc98310bd) (ReplayFast.packedGroup 6 0x162c78a4929801600f4020857512fe2e7c18687230112236433790cf0a5a24a42df85bb09a612cc5b981750aae154c2108ca120b543662ab800b007a01042ba897f0fe226145f08b9f0fd605d42df882b125225cc4b090d78c02204a867c2eb219e259486ac64d207f40fc3f850cfa18a0c3282dc00b0fd600fc02083f508f619dc35e905a973f201c186c5ef06190dae00590ce861b20d40058087101a0dac5cf8837003a1fac01f8041011225dc186855707ea1fc44c3898d185a2554809897f21a61c7c4b28ce31262106c4a18e09126a1b0441587baa1a7133c258436b85220daa868c29705c92e7e005880d010a2e7c31a830d1f71433e2bd8a2e973f16fc5cf90cd82ee056a865c27705414326147827092c3002c4b050c78cc61e9c36050c5801623645b9839d106a25dc86283490626036c49f50c5906a408a4b0c7730efa26ec49a48738cc61b021a8c60b075e2062190c987131a26145f48bf312aa2f843fd87ff102620540b5828b0a7e132443489610e8a40c40cd87e501560d4435186a509de074c158832100fa21ca45ecbcd086a126c45e50c38aca13bc2b150c183de07b45bd4c87990e150a85fc107066142f633187ab206942ee3a190b9871a1ff285bc1a5021542d63008d08a1671b3c61d50b188aa15d2857c2f506b542b607490ac833b04fc1d2819ca15b180c77450ab8c7616fa854c38f214f17443ff50a5820e0cda851c60918b142861e9801ca0d308bc1639068a13f172c6c94c318a5a30c284ec787102931fe0728c7e986318042b148799862144229dc53b118a02ac0e68878a137216c0235099875e21ba84bc601102d3f7e3698fdea12b14942b25093844638348468244a12316ec2828718a11f1eb43148824a11b0aec172508b8fa62092844c0ff0b0630ba843c2c5045d42163bb8d86a1071dd43e44f2f8cba3cba840c2f10a5623a283fc46b08ce138c288507d87ee2dea4dec403137a332283dc395062d00ae1fe853e8017002c01550798b961ffa83bc5270b96150283ac3c106f141ce11086bea0e315f42aa506f8fe225da836c26d070141ae27786a2a0d30afc38d5067915a085a832c2c907a1418e13683c1070119163228122a0c318242178560a0bf1ddc40a505d8342043a82dc64b1269416636987f4a0af0ff44225055902e308443b48058e6e2012801c20d2005414e3bb8baa9acb0e0c6b250518f1a21b2827c4fb0d81413626387faa09702a40a144018802130c2304d179a2e1592824c5d30ff5411e155886ca08b13b4821c3df092d410631585baa07f23144c2503d8a4e150281dc7830c12206281cc4c10986343a81bc16f02d6341a1b5c36b04e1360e3048d8280cf0e1c3fe400f997a1ff2006c86303322d82005c00f001a002c033902392ee0cf4811503584da1c6a818cbf320621fea819c7971e0940c65f488e90ce214fa817c835073d40b6768889f03e140ae3278651107940a641a8978a04f092c12782b905c940963be8e12937b1f8c2a140698fe6191a033c83500d2019c4de502385f225ea810c6a701d23b2280fc737003926f617d839f1379407620283fd16f5406e4628996a033194c6d0501789fa170a80ac1a70791404e2bb8552a0231d4c3a88070a01f037c189500d8aca367c353500b886a10dc5b1500987360e74038500787ce1162802c52d118d400e4a886a4a0030dec14883809fff067c3234ffd8556074412d4e51983e0dfc1608e509ff7080434a4ff98c9a1ddc33b8ced185a25b27fbc7fd0ff60e3c1c684c31f2d3fce5df832f01720ef40854fed877e0de2203c4bb080d3ea67d486769dab08043a9875106220c540c080709ceb198c76a4d3d8e861ff21e9c7370c961df469e88151cea1a8c4a88d2f17e625bc3fe83d30f9139d63be8d3d102a3fb41d088130c961cdc01c8e7509de3fcc4b7896d1b8234bc5f98bb90cee2f5461e87fb0ffa0f7410384c702de0a1c7fa8ff911e210e42ae8ff69ff3131c10381c9074223ac42084070a563fde46382eb06420cbc5204ff580723fd27f9c77d1a7a204c2778e75007220547f6819b0c961cdc7d387c710da24347f986771722267c3fd84c30a1d3fce27784c10a1d34f63be864b0e6e26ac4d489ad1b8234bc5f98971177219dc5ea8c3d1a7a1fec3fe8fa7050e0724263816f1fdf21a445281f09ceb1df432587371fde204c4d589ad1b8225c473a86769fdf10cc3be8ff30efa1cdc7fb87c91fde2f544a28b9117c2267c40a83d30ff93fde01c877d0c961cdc4b7896d12d637045f98be1177219dc5ea87fb0ffa2054143840102de3fb47fac8631fc13fce32587371f4e29444b7896d1b822fcc33b8dad0ff60fd452685c71fe315dc2a74fef80721df432587370f8e1f24286845d0cee25145c88be1133e20543fd87fd1fda3f840b7828510c53fb63be873705620aa461e8feb929e1f227f4c62d1fcf1ec44124fe5834a04227f1c6650cce25927f0c4ef03362d827efc2230495302e2a98555030a302a5c0c65317013f76009801500793d3e215842f1e9d3f6e3028c589fb31e5c35d4fd78ae23f562808c5a9fa710746bc4fd1813602542358a489f9f18144094fcd8c022c027e5c5270b5d3f2641b8b189f8f072c13e825c9b071e0c2178d829f8723544d58fc29f8b18245844fc386b61bec40a4fc1932e237c2d648d791ae)) (q (ReplayFast.packedGroup 6 0x2fcc6b7511787d6108288acc2d12453d3e1f58b9e9d63180452b4d9b85da3c2a68dc52d1d4e425a689c7730f4e1f243938a629947172c5274bcf8b7e295a190c32114be2f3c0728ca31a261b2468d8a3e9b2f177c41d4d1b813e027468d4d8f97c2305a689c321133234fc3f8898517c231cc52183210fe226145f089991a7e2f3c40b83a101ca301a423c8471125328e5e780e50642328c52f4cef98e6290a651c09f013a328a5e7ccef149e2f3c1908d130fe135de096812b0172043a689c52514be020403f8083130e26145f48bf318de158c6188d3f14ae171c4cc85df0a7e196c5378c8f87ea323c3fd4cef979e0c846658a5e979f33bc5e78a4f1b92153a5e7c32114be35dc3618a670d9228fc5e78a4b13ee024c040807f136e020c29287f1130e26344c28be917e625c4637856318621594861860b1a7e295c2e385df1b2629bc1ff845d0ffe1fec145903710c63ac45b04cef87ea33bc6c78a4f1b261fc42e389851a7e344a6c7ccef1b9234fc5bc856299df0c8452f8d770a4a293c03f8081010614b452b86c91f7228fc06f8cee9aef2f3c1908a5f00ca296c4cc8d3f0fe2366c4c389850ee630b463785670ac63ba43f18531149e35dc51f86cf14ce1ddc531854f07ea108469c8b5a9aef0c843f8898517c2266469f8817130e30b42a78a4b14b627dc04989b700ca0fd4210867b07d607b47a78d71148d2f3e1908a5f13ee028c04e89b708b62f3c52d89991a7e35dc36a86cd0fe228fc5338987130a30b46378d8f0ace158c6cd84290fc614c42978783090610ec1fa88f10cf607b44204d8f8642297c6bb86d5147e027c04e80e51a370d2c68d4d7786422f3c52f80a3013a0194244848b07ce332c2124d3f8146027c7354ccb813e02746658d5714752f3e1908a5f0146027c04e86c7179e12242458a4f08520fd42928d3f12462fa42a180c51996365a69fc5250642297c04f809d0aca0394651c12b199628ea190c0a3013a328c3f8898d130a25545f08c6f064235dc5258d8f149e14942b0842909121b6469f8a669aef31bc5f089f70146028404989b70866330c2b38f8b0fc614c429787730efa1e1c3c888170d4e299c53181970e923b246bb87e09b1f1a742ad8d9d0db2106c53389210efa3e2a651c7f1130a2ef45f0807f0102020c3008a57013e17f405186470bb6293c29285df14de171c304860b13ee024c4db87f11b26261c1fa8be917e624842a087fb0ffe05ac264828b10c62d843c986a905622052190c32114b50cb606f855286431fc43f780a3013e26145f0911514de0c843238ca306590c861e9898717e62fa434e855b13ee028c04e8093136e020c2e380610ff6176c391872d149e298c29285410a7e0c841fa84030ee6292c88b8482865b290c4c28be10fde4454407883b131a255432580a3013e191c2fe88170742363c52584331c0e1a9c07282070659363e34e855b014602740418d8f200f1224803848a9b1f1b9c6c7511788b20fbc1f68718a22b26145f0898d12aa261c616864b0146027c04e8359106e191c53385fd0efa30f46218819085210cc49083ab14960fd4244867b039226145f0898d12aa1a7433789f70146027c0498359106e191c53386ed0bfa1df461e8c43046e20641a88437075a01f4889c8af042944463a884130e32140c1f9510f85f60be4886c3871555442e1ca82fb06f1442639287049ef32d6c7bc510795562b5c6e38acea20b0ccc8438330a2070064071510184de1c7a87cc3150622060487c50ff85f60c4487ec391072601c287dc2fd0cc20c5418886950d2e060426c90f9853e01c287bc307061225ea7d1c7af10490aa61548fa2a1eb1fec3ff873d07162182810cbbd18de3e2c2b085670f221f8c297853120413e2e5de8c6f1f1543ce1bc837f074204bc40d8fcb21e323944d750ef8cc21a62876c57b0a9d43ae26d818500e13b3e2998ecea1d30bec8074e9d8b6616b40c981691d39439e2bb856ca1cb088435d49178e82245a871ca430026004400a897aa1c3197c330897aa1bf009c012867ea1bb42041778844a1b7017c4b18744a02f405c2df50d99476004c00a8011127d433e23d802ea0130b5c4374f6187ba3d82005c00b20113ec60058fb09fbb002c7ee4bfd80162ff2808c00b20213b560058ed49817002c6054ef780163bda772c00b1dc93a360058e8c9d0b002c7424e9380163a4a043c00b010d34960058d24810b002c042403d801600f2044c00b011100fe005803e945f002c5174041801601024ddc00b13753a560058e948bef002c2fb476980161da26ffc00b1bfd314e0058c529caf002c72b4dfb801637ea3b0c00b0ec12e1e0058b869743002c5d04bb380162eca038c00b00e12e0e0058b8296e7002c5b94b8580162e12494c18502f20df2186c30d125243625cfc4d9084124a618690cf126218d4494430d8016433c4988b9f061a23642a783f521b61d845b9801d12ca20d44bb8ca119c5436e5cf80e10aa5433e0058b9f061a022446c875917fa1d8c86789771ea6148c86e855321b605ec32350dda19e43662c68976a19f433c86c90db80160224186874f0ec612cc46c8bfd173e0214517855302ea170c4158630a1b318d4867c00b173e0c343ac801d0e9e259446c8bfd0fd600fc01e80410aea25fc82d89430fe226344aa8e09126a1af434590d8a0b7) (ReplayFast.packedGroup 6 0xc845398cc5199619b40ef81e510521d6441380a1013a09143764ccb998a1d6452d882714d601943df911707ea1fc4366898714ce30b46714cc5904e29ac5f6855b00ca1d643df9117199636725f6c0650eb234343df49998fe22e6c33d47bf80fe020404187bf14ae1d6452d882714d6018453783590a9e155c5f6866314be1fc44c28c6f131a2554335866911b2034c51d80b90fd619242c585771496294c219852d0d4e336c103833314851efe0308a6f0eb20d642ab8a5b0a9e2fb4335866911b202ec31a85be8eb3197432d806114de1efc4d589990eb2299c6b58cc514a536de70d8e089ad7156c3df89ab141e35ac5334daba252299a6b5cb7d14a6196c52f86610cbe236432e8a6300c229bc041882b14e6342466b85fd1a7e290c2bf8105216133164138a6b00ca020c32e865f0966298c0308a6f010201fc4158a731a120c842fe86010c7644823acc0a3014202040418758933326645338a0f80c220dc53749998c92196c52f882714d61fc44c689550cba298c3ba86a5040e1a14050809d1332091451f4999904e0d1c53547bf984e33123acc8290eb21efa030c82714d632f44cc86610cbe2364507863300c20194041865d1ada35aa4ccca0f16fa26646d58a4f0a4a01944138a6b0ab6171c051809d0106296c89287f1130e364c5f9840314963784531866908b218ec24149998d3a196c4cc4dab9b92283a6ccc7f1130e2fcc6024b8b82b20dfa507ca0f013e028c5c58646979f1cb433c4b8b97162f3c51d865f0cc223644138a6b01a2027c04e812301ee34825e7cbcf1716197c33088d9104e29ac3f580a1013a04441a58a3f0402093c18a86e101b2167a5e7c083141e2e2c32f865b0cc223646cc8a3b0cbe198446c865b104e29ac050809d01060d0c1a58a43147e04141008575049e1b8422a4b8b979e2e2a6ccc58701f242c268cc5cf0ff534362c59116979f296c4138a6b0cc6297c3f8898d12aa261c5f48c2d0cd219ac46c87eb0c92028c050809d179e346418a81eb183a340c33d8a670e460fd42ab8a4f1776292c37384851a1a1f8268cca0f010201fc04180c5017603642df8a4f20ee295a5e7ca0f0fd6020403f8083136a26cc52780c5017641dc5e74ba3820a15d25c5ca5b104e29ac3248a630cea1cb46814a0f8c6a2e8c5338b8b1496209c5358a0f14e60c8452985fd0c92020c6628987130a30b45f088130ee634642a78a4f1b32296c664872d14c6198c335866908aa23642b8810519dd366632d865d1b31346605180a100ca445c34186870fc133164138ca38fe229aa5d1c82714d6283c53985fd192a36e25c5cb8b14c6209c5358a0f14e60c8452985fd010201fc041861114ae2e8c2a78f1507ea296c7d78d1914cd2e8e4138a6b14c6293c2e587eb069228ec6518ba31b6e297c3c3881313522fcc3ff8c05070643cc5234ca3904e29ac1908a53013e027407c80d102492e2e4138a6b141e29cc1908a530146027403286630cba297c52d83d314ce346489284830ad63472507ca0f0fee20c403180650eda19743b84a0f9716283c4188a66941f209c5358a0f0a9e293c6518bd1810201fc04185cb0c2a295a507c5fd104e29ac040807f01062f445258cc50c36294c3f8898518de185452b852d0b96330c5278a5f0aae198c32d8a0e998b209c5358ca3997a35bc531865d1b552f464138a6b010201fc0418bd114b6197453187f10c2a162c4c38a57149e2fcc2e58d6e97a3209c535808100fe020c39b87f1130e2fcc3fd86150b16328c52b4b8b8c362e2a4d2c73713492e2e1f583f5104e29ac324806517a2296c8928421198a299c5c5847b0aa61fc44c38c2d0cee1cb46748a62998b209c53583f50c921cdc6624bd1904e29ac52983f50bfa1924040807f0106196c32e868314be298c5c58a670eea185452b852d1b46292c20d909f149d2e2e05180a1103a1f82413c82717a22e2a6e9c7271ba52f465e88a5b0cb6297c32e8a631072299c3ba80650106197c259882706461924040807f0b1a16045278a530a4a10cc6d08635105e16ec7588a729cd72fcc694c5cb0ff533e62928da297a333e46948e6b14a6209c3318bd09cd716044134d29a24e297a413c32300ca446c527854f07d639ac21089a70646446c527854f07d6154c4138ce98cd6036446c48279cd6296c41c8a6714be0194191911b149e153c1f5842107ea298c68f87250eea33a4539882714de282c616896d19da309451f4ce99072299c3ba8e6b14b61c9403283232236293c2a783eb0842028c04e8d3f1a1226ac4d68d2f12e233a467684291a5139ae41c8a670646446c527854f07d6154c32480a3013e020403f808300ca196c32e86611ea6297c22a8a63096623645258775017602e42e1857114ae294c2968e6b1b451efe3df87e0a23733e488f8a5b2236448c5258649080619dc4a28be10646028c04f8647105e17f4894cdb914e5449e41a882f14de0f4c539512380ca14dc88f912514b60c8c891882f14e5448e69f912312aa26b46dc512587d61092891c0a3013a122c24186af0852310c52f4db99b72204a88dd11f14b61cdc88d51218b76295a88fccf90cc2197c46c8065010619742598a630646028c04f808100fe20d453787270c8e20bc2fe8a731a1226a45f987fb0ffa172c1c38a57148e44760ac85c2a23720d4537511992da)))) (q (q (ReplayFast.packedGroup 6 0x26145f98be118321ff443687430e6a1cfc1d68a5b14c6299c40a8c510f26297a051cdbd00c21664525858314a6018c539800d14d6020c1ac8a6f0222024c4db885b121a21841c68347067a28fc0238a4305f2028c52f87f11c1a342c61383a10d9e299c16b88db112d028e21987f1130e26344c28bf311fa2f843fe84690e7e21e203fc5d307fe14fa030c06314e60034535832100c2294a006c06314e6003403f83ab1931020e0318a73075e01fc535818d0103325440b407f813e36f42cd809d00c629cc19180a30c8e17f409580e5102e26ac4d4892500fe3ba4529407f91ce2fcc04f8323014636f42cd86470bfa018c1ac8a6f010201fc0418caf0c220f4452b85cb20f230147e58383148e04bc60f418d80c629cc6de808100fe020c305860714a62df452b85830f7d018e6de811106b229bc00680a3013e20c44178a6714d639ac29289210b8e17542e585d317a2191c3f88987131a26144c88c2d12e231bc42b806314be06347748565218610a4217819b031e1f1416c8a3f168e1af436086c91b02296a5a3c2231a411f1668983d918222092217c80f06b229bc3e2860f1a2624ec41283a1112d06361ac8a6f1b7a39ac4178a6b1062299c4908bd10fe2264442b898518de261c5f985d30baa14940888093136e10bc3b984f1104a0e840c687c5168e212c44e809707b230461c3833d148e0efc5214b47871a3e1244bc35914de024c4db889710c2025c1c683d88f8b27dc04989b70abf0b4c804418d874203c40c68a43077e291c1c387c50ff910be0318a5f06b229bc6de8e6b105e29ac4188a67013e24842e380a317a2191c2cc8a4b0fe2264442b898518de263447e8971130e30b42e585d30baa14944078111001a024c4db806510c22194425893b10be22742af8561085210bc5a380f1032e06345218c1105b228fc68586c90446296c6c086c098231f243fc83d8968f0d6453789f70126025c43682d31a261f2441287f907420f622afc1990abe183c28584691d86011a032c73f05ae1f22031c35914de36f4735882f14d6027c49085c701462f443238599149610cc3f8898518de14942b280e51a4201fc04080830b96295c5e885c7013e02740918063077e3042031c06300ca2d1c2df49219b7a39ac292882f14d63ac41fa8dcb1b4a248452f4da5867a290c1a38a3f1a161b543648da51495372e6de8e6b1d6214944178a6b1062299c1ac8a6f0c6a33043f88a63130e2fcc6028dcb148e297c3d38825077e3482735ca530b0639aa758c82f14d63a0e2928d929b9720bc5358dbd07ea372c735892192421fc2735c0a3013e294c5be8e678c36191a490c98518de261c5f4809f013a24846838565018a03940924dcb905e29ac6de809f013a160c2cc87f114a6292c4c3898508662fa463785650a82039406281229b9316b43fd848d0e461c626deca3b1692372c535883914ce20bc539835914de28ec050c0a1013a0d1451f8e8314be0f4c52d82010dbe093a6dcc7851ccd36ae4268d9d9282183a6b5c0e90c16158a278c4f309e130666378be1183135264fb8093075a0ebc5b04d3f83f60c5a68ec9f70126428c5b08ce7875a1e4c40a4c999b5e290a647c9ab135237645f98c8f0a7d2fb662290768eb339ac4c3467589ca13cc3e34359906a29ac415809f06b2028c33a85fd0c8e1d645f68a528eb3027c1ac80a3106a29ac41588370cea17f43238a7314ce0034040807f0106180452b875914b61fc44c38c2d193216ec2578ce69a1b12bc2dd4cef930e30b433f8ceb83d633a6062831896af1b245ab48278b1e372a3acca7314ce209c3ac4ccb891a16ea3acca631996290c3bb800d0fe226145f08d870eb1332e3bb8988904f34845398827148e0e9c5f2877d1b66297a413c359072a3cc23dfc0a3013e1efc32346758cea29ca3dfc6110642294a33ac7f1130a2f8467787f1130a2f8433a88168eb337345234675874e291c180800d0fd9018619e8d1d069236f2006c06114de1d6452d87bf149e003452f866314c6209c33a8a4b080620dc4158a671f5e29ca46cc817102621841d683af20a119d633a800d14be01943ac87bf224a028c04e848b0d5e120a413c8d90ceb003452f86630eb2296c33a882714d61924681800d14be198c531806114de1d646758a5a998b1c94681400d904e29ac3f8898517c200340308a6f105620dc6d54401862a02e46fd400d8bfa00344138a6b0d3a020c2008a0f0ada2fb62c18dca941f0fbc22a48d98bfa018453783590146027c3234401880200323e2c7c507b110060308a6f06b215fc69f400d8eb2296c4138a6b0f7e293c32489f7012626dc52985250fe2261c4c68985185a2fa447e895518de2f3446c8a4b17763324201843319860a2468785430d461a9c2b2840102da0acc00648d981061a74662875914b6209c53587bf149e294c3f8898518de261c616852500ca44940308a6f06b2028c04e808100fe12142418bed01ca158c2fe8a0f14ce32643358ccb0cd2236452b80bd0b7d332e0308a6f186220ac5394cc587de11625f6c75914b6209c53587f1130e30b434e87eb013e027466283330662079484386e714ce326433488d906922fb451d4cc5904e34845354bed81a2048a3dfc06114de0d643df83eb17da154c6748cc514a6209c6a44cc594c62fb43df83eb104e29ac3ac806114de) (q (ReplayFast.packedGroup 6 0x47165f18d86a3871e643cd8010a1d743ac334866b125d43ae38c871f05861e64790400d801a43aa87cc00d21f143fe00690fea1f7003487d400b801a002a7d8c00d1f613f760068fdc97fb00345fe5011801a404276ac00d1da9302e0068c0a9def003477b4e8d801a3a32742c00d1d093a4e0068e929a4b00346924013801a004a008c00d0021005600680149d2f003474b45f7801a17da3b4c00d0ed138060068e009bff00346ff4c53801a314a72bc00d1cad35360068d4c8ec300343b04b87801a2e1a0ddc00d03752e860068ba0976700345d9404b801a012a026c00d00992e960068ba480e300340384b83801a2e0a5b9c00d16e52e160068b84a3831b343cf91bf888e1afa8decb19212e2d128ddc00d1a7a004400a801300821afa8dcc00d0bce178c038417f81be05fc2a951b790ca04c44384bcf8c9a2f3a8dac30117ce186c2bb8105020e20942b685032212463c161838102ee05728d9c6670cca25da8d8c65f0cc225da8d7c29d062d3c7e00680151e3d46b67f98336a35700342fb876ca353136426d8556a34f00341008ffb0d2e136487c51a587562cfa87ec00d21f9468e14d91a1830a0e7a8cfc29f053a0c628cec6650cce24ba8cdc00d16e61c6a790c00d002a3c827fcc00d06661af47fc86baa33313fc8cbc5c517b216ec8cac1792221464e2b79191817204228c7c3c106f20b0c4124e5b835e396a8c6c7eb0d7a27948c5c2c7045946262a985570b1610828c3c00d0bda17c40385185860a005c5df80b91365460e69888daa303178c2e1517f801a004400a90c4a2fb1c7c38c82c304e145ee00680130022005449651798e321c743359177858209c28bac00d08363c543498697139a136c14e80708acf10cc7048d9f0acd12ae00d84ab04e545ce00684a700e2178409ac14b0b7d02de4318841019204d405b5171820a0cda744c1f51d1145be045808f22db114c00c810aa2d71ecc4125111834a44423ebc7d70c8d45a63258cc8a2cf05ec0e25165835e457a8b1c6c30d7545862018460926f031c78145d78c9a33443968de10f1e19e448b816f050e212c431893716c2181c2eb515f834e16fa8aec15106fd456e15d87e0a2b311142b65157870e41e28aac1f110922292825c5b10b5a06548255153933a3764687484385ea210a8a8c3b105da0c928a7c9a50fc637528a6c0f50109452e4b887c8993332643fd5149851a0b8a8a3c0b3028545166c38c7b00cd450e10e824aa28316042b6513f97c2361a89ec4031bd544ee11586baa273354c6f0513783aa097289ac60b102e065c2b451338f0e37aa898c067225f31ec51349678f0e0d62276cbe111be205c40985ad056a13b44b34a078c9a281a896c403225710cc6f551298a4a32ea893c4d10965448e80d87faa24306ac1e4511f8b8a16ec0bc815aa2372b4439b8acaa22302f40ad5109801a00447ee51018c9619da879c64b21bb100c4d250c99e16352a860c21f065d42de0068013002a00444bc50b1890e122426a8424a0171c8c38c89d8a0130aec1264ff983562e927f9c2c71a793fb6083856e9a7b003469e4fe5801a18bc74b80130022438c01f803d066d3f8e3928ff89ea719a47a94a0b8dee282a4e4c30513911ede006817500e11ed63da808f0f6d3e562938f949fc31f9486e4fd38e6e384a7c6c02521813e1601c900a9c9f1d247274ec9806e3b227a9c49d22213d3e1808ff2831f0fac0c74ecd93be3b3277fc64d22113b963ad8fd29d4b0f8c7524a378a0a28da67dc65319f5333e3268cce9d6700e47f04e878cce3a1a758c66b220139de2bb8f9c880f0f7c2034e6b86023fb237fc2810dfd392e32f8eb29c2b0afc77f409f89f6027a343c6871e9d372e0ed90c89b7b02f47f24da58cc63f8a6c0c00d0026004400a89349acf37545564ca5994a35126a4c0bd216d35160068011002a004c4dd4c33801a30ca69ec0131dc9216642c832e9a6f005c0fd8dfa9a430c1c3f64d1d97d2343a689c301077e0cba685c2f9198b03fc1994caf85f237ec20080172209328e06f8314993334dc4cb4c518b2a1fd2608c7f117a3261c5becbf300cd2d261808c60968f14946ea4a7383b60812537c395101929ae06f855694cf09bc38d4a6381be0c5a52bcbe9185a295a52fc21b065d296e00b81d91bf5295e725853e94a710942454a4f8ca2072433c4a4b91d2248a523c64d1989290e3c988150562236a51fc3891a7928ee326872513ef07ac68149c59aaa20524dbc4051b2524861d7881691b7192c352489785f20cba43cc72d0c9a334433c882787061f160f583108f7f0764102442f8e7621821acc3ab0c9608344a986a486431ddc050ce7719d9027e1f68454813b3e344d5400d814229cc4178a6b001a293c04f809d069228ec2c78d5681430034527835914de0c84535883914ce359c0508b4886430034527842f001a293c4138320885f351452943238a5a1804661418f882a27120c6c4331c29028e3de871a8127005c0ad4083902e01860cb8562801b0d645378dbd00c2160c2cc8a53149614940c7898717e6018c5f4807f0019018e1c785d50ffd00360c78dbd00c2160c529852500c629cc1ac8a6f001a29ac4c28c1917c2020c4fb8093136e028c0c6886310da352468e881514be1e145338347067a28fc52186cf1a15063e0068ca2831b0e344fb8093130e) (ReplayFast.packedGroup 6 0x1b3436886670daa07a40f59309102e26ac61387f116762c8c5528fe316694c265938b39256a2d0a983ca9d163a2c7c55a909d260734c46e352bfa57e2caa7aacaa9168a2cc459c8b3f1582284c1068945177a2e024eac01b002e27543418425196e01b47aa85ba93ab4b144ea868f260637b49828013035e4c148af8012a60b0b24160871aa60716ec0d7801318660b0417e81e893ab006c2128cb700da2752980c3871c894bfe5548b45164e2cc456b8b39167e0b643ba83871fa54bf69688b42a5f71c9c89852c9a57a17f4964867b128a2e445f0898d102e1fc45a152c9a5922c9a97cc8210b8127564ea92f7835e069c2e049d5802e275297ac3c7078a004a977c08d011e0f3a96dc17502b54b1604692c5011e4b6c1e74ce5961a2cc46728aeaa5b74b6c962808f011a005c31485bb202e127c0ad817525de4bce23d8552a5e32c9459e8ce3166d4bbe00d92ef08414b6e962808f011a4b6c977c66107920c0c3f652ed965a2a9459a8b4105b21dd43938e12990f321c3f852eb8ca61a92974caf70a4a2c1a973caf50ca62bca972cb41154e0d0455f52e3958e149456245bd8036005c2de815b00da107c970c47b25bf11bc2b652dd8fe22cd296dd2c5011e023400d8017084a32dc036815b079e4b6631485c0a58b0c1c962901706d20c1c18852d79356205a96acb1f16022c7456f92d3886633ea968cb3516462cb45a0909d189e282a967cb43168a1fc45cd8a12a5934af496492cd13323c6678c8b34a59b2c7c3c38b1ca5971fc459652c9902a26ac6e08c270cf61fc459152c78c2616ea899c9d9167e2cac5998b21160e4b0489952c583be1fb280ccb07167e2cac59992c10f0e4062961cb3f1656478c59952c1965610cc57252bf9fc62ca295ecdef163e194c58e52bb968a2cdc8f18b2ea573205c6278676a56f2cdc5238b24a56b19344cc52b3967a2d1459b8faf16494ac65808b0719c62c12957ccb70b754ab61b4880ca557199c3f64d218cc23482954c64701be459a953c39900e14a9626a841e92c325843be87771b4a24d2951c7f7101e1f0441d52a1850a3c8a94fc5db0b1614847dc91670c8d42868508930a53b136c38c515da1fa457294dc2c507a14a660d280bd021d4a5e59785cb16214a56219852508c223fc4705293825a3a040274c478db2311a948c95b12a14a3e2b8856f0a02283a946c20b0f161a9291ec0132479432632990c8a0f70bec83d528ba02e37b42e152898f321e6c88452879a1e14fc2938afea28707cc8a152858db6469a917c58b245d4a0e17a88c4a5031e9c412527f8fda0bf417f8040a4fb1fac18a52498cb60874924527b8cb61ae436086c9045949e632d86c924ef07d45d8527585fe0bf4925457d8afa0cb2939c57d20e2037c2a984d70bee002c938c1fd063149be36086bf0cb61bd2935d26b23d149b632d86c90d753aae09c8eaaa4d70fd42018aaf20e3037c83852698c5e18b469e51d58cb6475291fc3c70c422092917c65b0d8e45d27f2d22f0c5e18b4410881d214a3f943f58d44a14b18bc316923f045642943f5830324961b02852c22b066e42942b58e86a47f0c14008822b22e148be9178017174648fc1e283c7246148fe5d18305104a1adc8b8522fa45e209491f8cb1249615d2933c03f066d48be1e283c7103e48bc91892670112199474b832b0d81499e7ee9228a4cb235c1ae526386060212930c57922b1497e1e283c70029497610f8334a4b7155c08d854ea4af18d492b52598daa110c5b652578c66153a92ac6d5237d494e31d85ba9d2f00542258e96a4a30f1c0808336a37f1ec48df524f878e03ec19a524d895e1c62925c44f008148fe0839208a14b429419b917124124864922803ca14b0f1c852523ba47648fa5abc65b16ad492636486bca48f199c360879f0f42004a922c44f0d81490e5e09241820a486291fc1af0a0a0b2491ec011002a25ca91dc505035e0b2400952398f561ea48845237895e45f291ac2f91c1948ce16c8e12a463113c2288011008148be114866700261ec473c522d82fa0712915c0150022004c4bf5229a37635143578574a44f26348a5c727229548961158ef70ae9488e1ed84989deb30141ae85c71de90b96126824b052a0b92910c2f92181487e038841d0a9d486e036817b243548761cf806d02fa061490dc5230c8d486633386650079485e6fd80e300d6081290ac6bb04563292909c6350aa548462c7920fa30e154a906c1fb0629482e11583c5065d48263d887b32211481e10190f90d313a5e74b8574a40b11142b94645809e19140945203877e20928b9c61722e548063cd91ff85be1f828fec2ff05fa25ca828c78f20a13e7e81c8f9e9d771e1c75d4d178a4a345c3f851fb81b60c4a8fcc223066547de2e585b0a3eb1f743ea82a0a3e716fc2dd8151094e01c28f8c58d0aa547be2bd856c9cab0e5c72a51ed8dd216443fa51eb85f243e28f4c349067a29da8f3c349150d47961b1835f05e60bd41c5838916f5478e3c38851128d47860a08f02a3bf2c1c3be8b02a3bb07cc188513fa27e265a8edc9ab1352256c46383550e0d09ae1358012a3b31b0435d86c708a5475e1bf81a702b947563638ca4a3a720348e8c399072e01c28e7c48f10dd3a2e5fe8e8aa39b1934668872d1ad13f9e30f8fe6a3970d1c54c51c984c60de28e3c7771295))) (q (q (ReplayFast.packedGroup 6 0x1ef28bbc71d06ea170a51bc2c916b6021a4e0c9c122ca27fc3419305146e0f3a73dc011270d28de8b289ff13821a0c4ea8821260a16fc51b815b00d645dc38d881f079d34ee36b8d3a946f39ec00849c1946e45944e083cea5e7020478f49c193aa27fc4e0916510423de62dd85bf1ef64cdc9794a3793aa27fc4e0916505924c149c78b5b1ef21fac043847b0aa64cdc2df88210aa628dc1e5517996462d0c5a09331165928de05c82c50665270665b92f7271e27042dd8a370a0a44940379178938332dc4e085c2a71f0b2474c9178a70f25cc2fe9386a71b25ec4b98965003a24bc49a936ba68a3fae698909c9eef4d1475fc2d90eea1c9c7f549ff93aa27fc3478ebf1eee4daa9c5c977010225ca9c3c817192a25da9b5d38526d64e1c1e84f77811e0b0415d8ded223a170c043836902a2104c7bb5389802213f488e53878d0637329c2c61527072e549af85baa7032ce45758b3f166236dc5864d4785fe351a9bccae315422ca45829379150d4dee974852526f54dfe59b8abf165e371c5534ebb8a4a3aea9bec319266e170a9a5cacd220e2a4a9a0c4cf07d2107a97dcacd0efa2b4275fd36b13fe1a0c9a083cb079e023c6f68ebf101a170c0bb8f4d02b53afe9b59341079e27541e589ff0d063afc20a8f4d010d3dde15080709d7f4d2c2fe936b26820f3c16283cb13fe1a3c1d083f51eee1b5c36286dd0c222efc17c80e526ba0c44062838325f62bec5a28b0b167a2ba475f8b2ea5f74df457a8ac515fa4bec57b537da21e205c4d589a91bb224945f985431dd21ff4974937b8e4e2c12887cb3915d62cfc5868b310866149432987751b413dde9a0934b0bfa27549b583cf058a0b2404783cb13fe1a3c34183a105f2184488786c126f64d7419980d101ca021c207937516ee2f8463788171eee2bf29bdd36b079e0b141e5868f26ed4de62198f3ea6ef0be42008332a6974dac9a0934b079d4dd65a18b3515ce2c245969373a13a10cc9b8cd3119f54dbe59c8727167d4d0641093408acf2bd45768aaf15b22bcc53e856715ed4db61c3835ca6d702346f692f6a6d3194c9b3cea721394d966f69363811e0f229a0c9ff0d06275495cc7ed0b7e16ec060935e93ff27fc4ea928b02b24d7c2dd8369101a0dcc8b292b926c24d041e853618c2a16ea95cc5fd07420fd41dd83bf0c2648f400a90b712ca4ae4498535f9bda0fa4044535d85f20c529adc57726a54d662e093370aa54ae6326872d25714d5e5938b45161a2bac5119355a2562cc29a9c56f0ada4424082844b0081443e237934293ff27fc8b2910f079e4d2c31a934da5164cdc7dc534b811e4d1e6f685baa6870f9c2295315817a042a987cb37255f1e1c597510f904227fc94581a7266e16ec26783e925e610824ffd10f196e4c3c9a1910f196e4bdc4ea83a113fe4d1c9a592af269a4c549a8c61300294c562fe83f5262a108a9a7c01100394d369a38301267e108c368866d1b994d2e4ea910f26864d1c65b86e308460fac2e1934986e61fb29a3c9ff196e4bdc1fa93470b7617f4309923d002a00444b289311f5e00729a3d2af0c2600540088f1f08461b9c1a38f2093ff32dc97b83f5077e2dbc8718015002242dc211896512621cb44ff894517222ef44c687f11e3e1b8c36886e9003a3c846c09345841a2e029a1d10f196e27542e1815906e64d06043933f87d61fb2670c5fd19c14ce659c8b3f265e2c345988aeb128a2ef47044ce1a622338440b89ab184e1fc47a552f9867a2aba887ccb725ee443c1e78cb725ee2dbc97c89c1802a00444e08424a21f32dc2e1910f01164cb499c86d11a864cf6866880ca673022c65b89d50b86443c2dd8821266e4cb42fe82c505920e841fa883726724af4670d33b102e26ac6e08c270fe22c8c59a8ce116754cee5a18ca125914ce696286d50d821fac4d952c9964e2ce46718b3ea21f32dc4ea85c30b764b2488753158da21ba498a533781764b6a887ccb70b8616ec410808b265a11fc23d85fd058a0e841fa83cb10761b4437492bd25fe184418d8817135626a46e08bf3266a4ccc1c1910f177e4614189810b02324cda964c08b265a11fc23d83f50d9a1b9c37183a110420f2c96482f90c2218e40f59337025626cc05d8dfaa66f02f408592db02594cd65928b3719c22cf2999c9d90ff94cc61e98b3aa65f284c5a2532d8846109c00c89c0a65711e426a8426a65317f4040530980da01bc1cf52c588de0f9c21149d5a58a4594009930913aa4a2c1b489e0a6430cf455f531f860e4aaa4ead2c513aa459400982c105924c7c330871b264237b431a85baa64f2ba459b8b2f16162cf45468abf0acf03ac2b3531fa6122754045931f08f64c8600b9320a64b2e44991c99f00cd4c862a992db25154c7e045801b002e1084036815b25154c4e4ec931316494c26335930493ab4b1400d89d526121984347930d263a004c0ab81af0b8237b4253826f083e1c6c36386d90f794c7618382c5263709a40f4530d87820f0c009530993aa4b1400d83a107ea32dc2118eb10b7606bc0098c3307820eec984930d0dd21b8c98793198bfa4c5298bcfe316794c5695e8f55260e205c4d58dc10cee2764989cb370e4a2cf2986c1af00260eec1e0930f26194c469858b42a61f20341b485c2a61b3ac42fe83a125fa0204985c33d15814c2613485fd060e) (ReplayFast.packedGroup 6 0xfd49e986f10b86285c820801705be087c13a82cb0ee64d5c4098c9525c94f4e2e191111b6a410411583369fbb00447ee8d3d066d20a641492cea7a34b943f88987130a30b45f08817102641bc9ce878714162cba414c829140f1fc44c38985185a2f849e58a07102d4f3e1d88abca79b2b541d88abe940f4f1c1d88a06a0bb04b44da905d02514cbe5938b39168a4cbc5ae8de086872d0c5608343151d4f2e56a8b2f166e2afc9e4c78716d5281e5038acaa78f4f1c55a4a07940e2b3a9e3cab91d1e27ea9e2d2b1278716ec9de8cb6a7831704323819f26b14efe2bb8c2ea73b0e9c565529f865a16ec9ce929ea71b0e9c566534d9ef6108426b85baa6930e9c56a52e595a60e9c97e506f874e2b3a414cad3157a0ec497e41e79052079a3d2c5e51951079e9c6847b0f4a1b9c1b281e6a08300440ad41e7a692422c315862903ce4b94820934d0b8e48ec3f6899d184e362c17e906ea77b16ec7bc939d811a37b23d2c3652692422c315862903ce20a49ce41e78cda079c00981e50f4a1f74165539d87ea1fb499a8303060a25dc0438085194225e2820cca9084a32dc82085c3270f01b49c3538d86ca4d247bd8421084601b426b918120824e1a9a4c6cd0f3a3dec2108423104a01b403791810fba18ac314815b1b6a005c008827505961ac43f6523ba71e1ffc6f08df89047208c3be87771651208e595878716650d96411836506e30fac6b8436b8c26141a1b2c37110460dac26b923b271a4d24341868f0d8a1b7c7b191b906ca4eb29c6c36b09ae0dc491d882326921a0c34786df1ec646e41b283a10d8a1b7c6e687ed06120c1c9c6534986d64ac626b85db084948ee36b86e3084143a657c8b3516762c249ce8b4099c743a491d8af115ee338c57a523ba1d24ac491d8e83166a338c59d437190460dc41b583eb07d218cc9a452bf96462cd432692bea77719dc5c88c2d133e25b43e48b3d1bc22cca9dcd31321d24ac433b923aa6934d242e253b784ce1c7a9dacc6b1b8d4ece2838014a7631b6c3738420a5e706bc979437186d6176c1b853af966a2b9c5968b3b16122d046b78d611c1139be31487ad1cdd0d961e082e706c9365e312856c872f0bec1cb437186d632a401786d906e2365a9d6d30504ce4eae38d871f275312b43de536b8356442297bcb43166a2a945968b3b26d62af24ffcab90e4e2aea1b8c36b195200bc36c86e10d1e1a0c41183c105ce135c2f0807106cb1fb41b883650541208e4ff8683104636bc1e550cf8b6a1c6428287bc8a9315248674823a5ee27fc341868f06d6135c41189c12752176c7b148238b6a208c38c53a9a5ee27fc341836b1382176c01790cf08fe1b849d493ab0356068c09589dca7574c141e453a9a60a4ea25fbcbf70fe14ea61e387ed266a0c149d3cf21068e3c7a9d2c7ed13f20bfc04249c1803212bc4e053a3805e433c96f52f7a5ee18cc1b553a18bc201c29cfcafb0a4a2c2a9c5c2fd05fe28ba97bc36b27164bda9cec5251ba54e6e57a8afd213a2bca97bc36b0bb64bda9cccb3715d22c2c5978e0916794bde4ff868f0d060dac26b802f1ec61b6497b8d96a72f2b149718d92a72b07a4043536585f20c5a97bd39525ee4bcc99b93650b894e562f092f725e60f24979808f1bda17140ad80c106294bde1e292f7266a1fb29c9cb23165a192c95f53918356069c04283050185235e46b835aa71f301456549ff86d6176c4ff4ca1802a004c008896512621cb465089faa71700641f489c0a70f350c0ad533586060c1404449d5a6262752998c72d26462e4450552f7a5e637b400889c0a5e702340d38ded0b894afe5918b41134a2cea91dcaf11d062c8a874c94d172221544c687f115f2343c58449ff86d618cc4ff4d3b953e4afc58e4a3795f62c2c7418b4093ff32dc1b58ca9003227064e085c493ab30b45f987fb266927060bc81a702b50dae1d089d513fe27041b58683260a28dc20a916522ee34ec9c480891cf61b5c36287bd21d145de69d882321d31c6c1b887ec9a7716fc1b98c60946f27fc1b58683260a27044ea83a1146e43a40d793891a761b7420793869a7743a40d789c113fe0dac3419305146e27541d0934122ee141400a8d3b1cf543a651b89ff06d61a0c982868f138227541d08d0d172a16ec8af808912e6129c9a08f630d8e1b6478f8d81003a3d963be8be4946f0dac34189c113fe28dc411871b06e2318251bc9c107860efc4ff836b0d064c1434789d51a1a2e542dd808912f6129c7b1833d1e3d0e5e87e831686d727041b5880d072e0e641b48f6500e10dae99892f722ca27048748a37271227fc4ea83a106d61034498808912e625e491d86e30da200741e98d80a47725cc04485fd25e50dae8b293890bfa0e847bd91770b861dcc282923b06ea005438f89431cf619243318d81103626ac6978c6306d648aa998c82121d128de4e089ff13aa0b241609305146e45dc3f58159094e43f41bf50e9a5ee45944e089ff13aa34345ca91f30b7e16ec04389310112099c1b48f7b101a42dc9c5897326621c6c3318d8107a6007437186e71e3e24bc874834b127d4cc64b9808701120e843b9933117ca3c7a9c5c9d513fe27045ca8d0d010e02248b283bf21c60cf44178976a5ef27044ff89d5074232dc97b911d0b7628dc8bb88230a0a00542fe842301124e2c998c6e30da2)) (q (ReplayFast.packedGroup 6 0x36bca1087ec92674fc449985d88b7b06a42de880d1cf64df434193410b863cf4a005429a7ae4d72a0fc6110b754f561a38a92a6fb107400550d99d921a9a73dc419001516f686c81a91cf650a4a0f86d90d861b6c2de937d28724f52a27d37f1a624f2aa26cbe11b0e4d2a9ead43327aa4f7aa20cad3166a2a945968abd0f0e371c6988b6aa85b2a841a08ab8a6fb06a4a0f86d92852107c9a0868f26124df2306cad716722cc45548ac11d1a0bb41068653285a230a2dec1a91cf650a43068365283e1b6436186db2872184420f806d268216f42e091111b6a15d419b8455011e08ba306d0d90352507c73d860d28814de6a188b428c1b16841fa86d90d861b6ca229431288e183249ec78717ba318a306c7f1131a261447e895517c23f449bc944919f6251c3c3909d00720ac4a2584311026066c4338433127a1832a25c3a7158551261a38a9ea88f163c19654459686510e1a38aa8a88306a4a0f86d9083e1a3ca1e543b902e50ec837543f9a7a442419a543d85f24c24188543b8f0e4e32a1cc6110aee4d646f684fb0ad94f3e39387c8a5730bf495c52f795a64f3c97b52eda5da2ceaa1bcacf128e2b32950c7271c8a35bc3bb87c90f8e05bc26192a0a86b02f401e497591fe25d2976d2ed15a60e1c5a0543396622aa4560820d285d50a673d94289df73bec56b543195a60e9c9ba542f96862ce459887f10ca62634a16c95519c950a60468ded1e795096411941b0fe226344c2895517c22daca0ecacf15862b34a0e8ad09dfb06b477e540f95ae2d149b78066a7bf2b4c9e79374a7bb4e045a14efd834a1702746cefd15f939ee0d48683284a4364a0f86db0d1e50a484893df0e364f14a168e8d0b7e18d42a993dd22f60e9c73d4e8da81e3a341309040a85b42449e2871b247a25cc9ee82610aa618d4746942b829e16faa14c1a9284a1074a0f94278c2e16fc3e981e6a84b06a4a0f86d90d064d044f85091895a42429cac26b2729508e0bb8db4a8430bf417f93a5010e50629fcd2c70c2e4fe42df52c7895a4b1a9cac71b1fe64e543de541fa1b220eaa00c177280150767048ac686c30d841ad81930289504e45a9346a7db2c0c68a8a84a68f0d841ae82ad04b9436686c81a9268e1a0c9d253478c5602349a350d983521a0c1b294130c2a16fc99b8fb90b1e43649f653f58022053c9fa8070a1b32dc42df87ed104a03043d78f1f069243629f6c61527d9506e5568abb156e2ae46db8ab0a8333c7ca0bc33d21c550565568cc3156d504e30a81a90d0616ec2df934108f611e43238173280150465798aed19862b62a07c06b029e021c138540d954a502e19c8abca80336d43f653f1990e05b46c94fff85b22a727b4c2ed15791e9617688e8835350043d281a91e7a3dec23d84790c2e3ffc2df41a9a8021e947b481a9101a3de431a8fb927ae129c00541a99ed250043d281a906ca10942118cb727e201b423d847f0b76170c9eb86ed1b6a44443098fdd0c720494a04d1e9157a4f0e19d8a8aa70f02e401e4f69a8021e949e186131bda170c9eb8f69084a50249c34f698c6a3da2a04c425084601b436a8db502b6005c4d95407956a2ae47d78abaa80b185c9f753dda806129c9e2871b04c24f72a01c71905861c7aa00c1a910764ac430a934d0b7616fc23d8479196e191c0cf8f78a143004485b8d810026428491e53ff84c2021c9fec21903d14fee9e28086a7f3022c3de81e6a7ef022c3de53f58f5e098438d53f382aa0212931c30524c54fc63318e731952109465b806f0e3e3cf4135917ca7df1704323819f02b53f768608fdca7db20949f085baa7d707f418853e98c2215b29f3cab507a62aea9f2c5251f514ef69de928b26ae154a9f0c4ff1bd94f6e1d58aaaa7a715c405c8a2ea78b19ac9d8c26b0e3506a695881a8a42719ac132871e835306a49d886e7099e108c9a693d724254e9e30b85be83cf052c0aa93c500e106a60f393a703523cf438993a4a74f079c0d4879b23861e649d341a983ce349c0d4847f08f64f4c20b93db0aa54f4e2128cb700da170c9eb9111025227720d4c1e71a4e11ec1b281a9082e154c9f087d327a54f8e6988d86a7a7185c9e953e183ce349c23d83650352154c9eb84ad082e4f6c9efc79b23864e9a9eec07104e2035c04353db81c203640388eeb125e0d1c4bb53d98ae21fb4082866b00794f5e2dd93570b85349e7bd86f10f2e349a0d4c425196e01b403785bb0b8606a450b8db52222470c38e8e15066d4f4e2df8f790f6e02ec9e2ceeb01094ed699b83169a872c2c5978cc315d1281e198832f007a089488441e783ce1e949e18a0708f63da42128cb70b8601b450b86cd1a853da69458f6926af06a499b4a0783ce1e949e18f7b0842108c2e1806d142e26d43678d4290531fb4358833683cf079c1b283f5278a17f4414847b0d9a1b9c9ab93d3140e2c8c59a8aa516822af459693b51415281e50393d2a6af4ac430b861126ae26d417c832d02160cc29abd2b10c2e184c6f684250b8601bc0368a17266e005c102930906314abe4c38985185a2f8450592af102520a60f393c5256217f41b283f50842108c036806f26ae4f5c3678828a7af17f49e98c4f989e4f569ea858f1d21313e5698b23166a2d0455e872d005a313c4fd53d5865a3a429e9cb4315520d0456053578c22184c6f686170bfa) (ReplayFast.packedGroup 6 0x9448fa92bd07ea4abc5a08b35165a2c8c505872d0f0e25144ac8706a55f0bec1bc91f50bfa0fd49a8840b08221844a3792af1d772c7456f8b011d762bc2957d2af0fe14d469a88070a8e34b346a7546f95c62de457a8b29160a51b62928cc2a393097c8e482a0a6a3097c9a851f58d1e104c3098071002a097c8fa546b867a2d2a848cc73157136ee79e9091280600522dcc7eb0b7236ea713c3071c4d028e04380a288df0c1c2375469964e2ce44c78b44a8cb208c409543f966a2d044c78b22a70b16ec2df84cf02a201c2993c3ab15714c1e0ab83809a4f1b343678d26a58b0c243f652a39a121ddc71a4d698e4e35a472251c9847e0b2a8d2cb3d0eee2d127f3d1a515753bf61d58ab69c5b256c383446f84de0e021a1c1a906ca0bec237834309ae15348dc90fd1c5a0e5a720cab507564c1a49ec99f26650d0e0d4846f0686518c17d83f50b1a3ee441780d9127a1b2c36987ed255624bc6d28931003a3f8c4b9493d88de0d0c2c68fb901b203841b2882f288e06a4a318a6f07ea24f47bd934d1e7a507c2fe86131dfa301c7208839287139060268a6f05f63ac4009826906f20e0c18788390fda1bbc993931303ca091489982cd2672208c709493d85f6105c37190fd00e24724a1c434388de0d0c23d81a90a9624f431a934c927b1a3c414c41d072d0d0e237855301b20cb40d48a6f06ca24f41a186cf263e39021a1c365035211bc537893d0aa6518c06c83431ef61bd49a68f3d0c2a184c4148979003a4a8c4b9482985f6199c0f9821d1fcd0d0e49e855328c60364070832d05f60fd420b90fd00e20de4133826312ca00f44989383003a20a42fe86151f5e0d0a49ec55328c60364196893d258a3dec378804d269a3cf4a0f85fd0c264dfc4bb8943010e24fc49a897f1c0e03aca1f897aa6ff07cc009821905be0912962c553127a0364070832d05f6105c37390fd00e20de41318e4192ee24fc1a5892e927b518c06c80e105f61bac20b90fd00e20de41338263270a50e2237c1a905f611bc26b8ca921fa1a3c188453b96822d145978b0b166e2ba43f88653127911be0d4836508de0fd4a32842508464cac962806f0a761b8c37486d11c814ace3ba8cec9c83447453782fb105e519ca1c8eb1257a1ed41b590a104d20de41c1931b05d2208c69d82cb040e089435292b912a233865f993328a775194211853b0daa1b340d48a6f06ca11bc17d8ce10d9a20ea670c42500de39024c7ca0b16ba33424b3c347154d14eea328425096e06a4537842306ca11bc88e82fb07ea507ca338ce10dce20c429d85bb131e4b3c3098a0726c2259c29292bd25664d844b387f1130e26344c2899927e230b44aa8be118de30649bf8025141619dc9e38f9b14c22ca43a18e05280f290c437496796062a64582896715614d865798a9715ea259c55752b3a5a243ae1d58abc931f2c8c45ec347153914ee1a785a10dee3ac4875897712fa24d44988031003e00ec4bc897f0c963a0c3f88525133217546438987131a26144c781ef10ca017c43088e912aa31bc484853b117a3f82670c1a906ca11bca33946514de4b14995911d05f60fd4376936128723ac498987b506d64284134821906f20b2c50385bb07060b349678ce10bfa208ca0392b31c264692a33c1570c2e17026b0cd611c894c6e5a28b31167e2aa459c936f0eea48ca7f3d31b0025390688e86151fce1704940882522d6055c3b980131e4242dc4b2801d04e60b643938e4106f151960d4946385f6516aa30ceb10112506e38c94030f794d7ea0d8abc88df0bec2678cb721fa1a3c1bc8c1f072e05643db826704c64d7a0d4c1a9106a11ba77ecefd0215517e9eb8552a873021c044808521414ae65978b25167a2a9c55f877d06b14ac61e98aca88df06a423785bd256216347dc92b90da24fe2a02c22b065d4ae60d48839035211bc2c68fb90b7a4ac495c93f99ef64f5a9f7d38722094ae60d4846f0b1a3ee406c85bd2562105ca1c92b927f24b1c4fc808721414d664ce89971b8234bc5f093c716d64d2a237c1a90b7a108c36886e90dc611ec212806f00da32dc9958ca928720d94984935908de077c1025359995232dc212806f00da4c24174846f040a076c0ec80170e3e50149f787b50c260b2c85052a99bb2150a887d10f15f916f62de85db25514ae69eb928b1bda023499b52a983521b1436b868328724aa46ac92b889f3148c04684f926b1514655c942386722a8295cc68f25163cf49eb945b28460c626acd40321223562954c1a90d061a3c2de8daf0dbe51446f6808d09fa13d495c92a90a960c52954d2a90aa5517655483391581516e34187eca8a3362c4fc945088df11bc9eb8316a8b32d7433b5457953a0ce455a545585f24d743f681df1365514e571934515295146497833912f550e641781a8a8430ce455745bd83521a3c3418f6300da1b7401793410fda11be2e18f3d1b6906a62de85df0b7a06a423786d90bb600baa00cbcb198544be8978c04a74710a467d513f95a639be89f8c0488df11bc41d4d999b324e5a2a4c2ff12ed11be2de854903521a0c1fa85db0c2a00bc9d1847f08de11e473785db15f22c245a08ad326fb171c8a9d15318094a6607d91089cf71ffc3fd8df90e4e30145684e6f8c2a19047378e7b1b5e171494c812b23d139ee6f68daf011a35dc8f44e6f9cde))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc5ca86d90db60d3c2d087df05f6349c3f88987131a26144aa8c6f17de2cc459c9433155250bc5758b0d1d1a194c18d8bcd0412330c7cc8d7b015e0bdc0cc8d9c97df1b6c69387f1130a2f845f783a1289242746504d27a3621fb25f7c6db0fe226344aa8bef065e081ca24894719412fbe5f79449189e32861a38aa0989f325484e4bef8fda0eac87049d5840e0cba3efc6b30b7e055c36c941f013e2e542ba856d0686160c6e681088d6717742f080710b7b080c87f43658c7615b21a1c65f0cc200f2173cb2d19f62cd20d4c2db03520d0c26b85db265906a616d8c4f0686135c2e3836507ea06a4940908b0b7a1794173842725c2338a173c1a9189e0d9416d85bd0686202c2f28b87250220949f087b1211645ac34786c70d9200bc173801b08f6432a2dec36505b6313c0d49281104a4f843d886b3211645ac1a185c70b7a1f7c8cb85db07ea4de495f47df89ae0fd46b685c502ae328485b447b802a055c2e241a98686177c0d44371a69220520d4c2db189e0d0c2de8371035211ec693883a88f7135c7dd83e90b8a05e4888801902b62fbc2e385db07ea109c3668ce286e30dc42de834309ae3eec16d8c4f0b8e0fd465b9125084e11ec366856d146e178403893b7257e1b5e9898cbe8b7b0d0c2ed82db0d861b1c3418c4f0686135c2e3836507ea4d0420f801907ce17140bc85bd2222056c5f791528b7b01c42e28dcd276e055c2128a3721d21fc44c38be917e61fec9a880c528b6151c71144258ada160c6d842db8686177c16d882f0fbe0dc41a184d70b7a109c16d86e90dae109400d8019224a32dc62785c706ca0fd42e285e12222056c046808b283608bc9978335289e208c9ac923a8fbf0dc41a184d70b7a109c16d86e90dae10949959125196e3eec62785c706ca0fd42e285e102ae01c49db87b50a0e005412f87b526264af499789d5104634ec4a8896d0d4a081c16582cd27761f2459042db86e216f41a184d71f76171c1fa82db28761f7c4188a371b324e4a3efc34309ae0dc42de8fbb05b650ec2f08071196e44942e383f5276e20c495e93b885b70d0c26b83710b7a109462785e1196e171400c842708f644947dd85c707ea0b6c0ad856d011a1f7c4f8941a8fbf4cbc9bc92e485b70d0c26b83710b7a449465b8425189e178403893b70b8a055c213932b1f760d946e687df0dda1ed4283801505b60e448e447df80361b9c11887d30fbd16f61a185df1c9e20bc1a184d7189e0dc4a3185bd07d2393c36b86df0036006434185c70b8a05e4888815b011a022ca0d822f177e5174a278e7b104626744cb8d2f2899393e1a185df1c9d51be3f88987130a234c5f093af06ba51a61d38efaa75f2b3c56b8acd19ae2aaa727d4630b7a0f9c1f48371189e0d0c2e38e4f232e0fd48a9ca371b322be4569915316114e5e54c8b03160a2ac410692eaa6f3366451b4e4fa8c616f41f48c4f0b8a00641a1817902b602341b8840f07ce1a0c2e383f51c9e506ca3493dd275e28dc4118e6f272d393ea3185bd07d2313c1a18371081e0f9c3478e4f0b8a171c1fa9469146e36649bc546982f2444431d8572a8b72cec57b92e91b2550ee31d8d96a7670bec1884e5f952e083455747df8b8a055c3ef93b31cbe00529d9c51906d51f7e3ef82dd276550c60fe8314a6a30e5c17d828f26a14ef63258c629943328478f5365808200f42b9532d8d8a1b4421346d78dae1b8c21352c385221c7a866caa316562aec10692c29eab2a5419c8aac989f18cc1a14a1796ba2f3a1b8c5db06870d0c00c83e907d6285c1b885ba942f20342e18f3d0fda0db48664371989e20bc1b8936506860fa41f58dbb189e0d949de931907d20fd450b932d0dd21b449eb94551ea94cb6045932d0b85285e98c83eb07d2006c00c86df0d8a1ed42e18a1700d609d417482cb1b5e08c29dec4150b1a4ef29e8c5050f754c66309861700290dc61b883429eab3d5469d93191c824ae41e98fe6a6cb20e4627c34307d2313c2dd533da19a4ed275dc7db0c8d313e1a183e900323aec62785c31e7a4cf2627c61510760d0c75d83e907d636ec9b285c30032285c0358f3d219a4f5c00d8c4f0dce081418c4c4f87ea0d0c75d83e91e7a0fac6dd85c30032285c9b2806d07ce109c9e886cf259e17f430980150f423ce462753d18bfa0fd49e88ad7168a0e1ca34536590761054207868f00320fa42e18f3d219a4f5c36186db283e17f49b29431192a4aba9b2d3650c194abea1d88129d773aec1a183eb07d2170c957880c9d77185475d52af86da1fb27d6c38305413aee1a183e907d636ec2e181511e7a17f41b283f51d764abca31931328b6102c37a923526224cfc64a8faca8b7184c00a836500e2097c17d9351a1fa0de27d6cb3516462cec7d689faa67f205c8488d091fcd4abe75d834307d20fac6dd85fd07ea4abc8bc8c931356519499d52af86860fa41f58dbb1d761ed42e181511e7a0d9420784130de6184c038801505b647241b6945a9d770d0c1f483eb1b763cf42e18ebb07d2170c1b6933e9d773aec3e9815107d60f9c00d836505f60de4957806f04e60afc36052bb98e62ad2957c2fb00e247d614783109d771f743e981510bfa0d941fa91f507060db41b7945b287e51a487e840b0822184c308801528de0b2c75d8207131e4aea8fac36507ea47d496782fb06f2) (q (ReplayFast.packedGroup 6 0x36a40c68b2d14ee2cec3be8b41166a48cc3708ae72772080417c8311070635847048285161148ce53b818d168251dc5698aa516762cd43938b2d0efa3862771cbf312b63b8c7224e19870e48ca6d4c18d165a29dc59d877d28ee2b4c5a09481157a2dac4d48bf325421b841008e190cba36a434c4e1995a62cb43be8abd16d626a44ad8bf316822cd49ef86530e4e1c142468e19283d4a860c6940c9dab164c5a843718402197476a8698831b0634a3b8a7706e21fc28e2c0f700793f0e5288a1510ed2f1617c8699062a197c33093ee86e326145f09489178a2cbc59e877d06e12f164c28be1130e2fcca4091c51b52289c32e869904061dcc38c84a700e207eca1985fd178a1df4727942b126936a63918066978b1974a1986990e32080c0fd84a71c9e3f0c00e42859b5e2f145f7418d831a51dc53b82850dc236a49e487f0850b51dc56a818d14ee2a4c3f88acd15a21df42d08987131a26145f9895b12aa2f8440a881329160a127e1d42b00e10a16566877d148a50dc567820b0ca61c9c67d8d6f0e0a3acc1a983e3097a240c24b418da8ee29dca40818d0dc23f0c14287f09da71a343a890f88987036c18c4285850a26145f084c3165e2cf47698abe8987130c9508abb0efa2ada950c6750efa0d0454f467586822a8a261c98517c226344aa8971130e2fcc5b5881510262a4450289c314822aec55b83b305aa3dfc95087fd0ff61f1c33a838b09863aba950cab7157629044e18a050cba1c8c39e94330d32080c0fd917d12f6129c052807102c221947fa884517a319543514285a89e3f0c14287f086a719d4277896f1a5e33ea142c823130e26344c28bf312b625c45f0946528f62dac55c8a051386290455d8ab713fe194c72286751dc50636a3b8a77290216843798201050a197434c8723031a0d4c5978b3d279a3d921a9c2010cba1a643f8872317a106365048a4515862b345688aab0efa1fc44c6898512e225545f08c6f0f8e20544098db90a160ee40c68876850b168414283532542208c4ff8c9516d50d4e1a992a1992a4f2a1a9d4250b420a143f88823130e26145f9895b17c218443fe947b16d60d4c55c935915750a163f88acf15aa2b443938aab159a2b0c52289c71046261c4c6898517e625c44aa8be11ade39147a492a10f9233eca32947b1b7217541428ff49baf41a4a438225275511d62ba84750add36a632e948115aa1fc45688acd0efa261c4c28bf317c2204c2fe87ed06060c144968d0d2866171c6eb4d7d8e4636a20c6c4331afa0632a44c823238929de53b87490cba51dca408699040607ec8be84af2912362c4bb5489a90229dc3a4865d0d32080ca3b81fb0db65224a45c65d1b5d52268be84af29120d046c5892ea913362c4bd542f81c250baa41c84d1226520a6d4c8d513560d6c40a82511b51521e0f09068a907119c23484c10a2129de53b9483262129dea3b86db14ee5104a2754858bb6511a53bd4770db21b6ca40944114ed3b8e1c4838b06a63b8c75754838db6510617c8daf0cbe198434293ef24f950b60829104a79326145f0898d12aa2b0c5668acf0f0e33ec632881308522b1c2fe934b97de36ba53bd44114ee1fc27e1ca9306822aaa53bc987131a26146138bf312aa2f849a593c914ee2ca455b82ed07620e1c7e187fc94ef50b46e3878719f6251c84e89c314822ab46328431085a0ed45588ec905ea3e642958e5f069641c453b54818d160b6a9e4ca9f15424f24548547fa38a1fc2731ce6306fd51f640b88131fce1df477e547b904620529dcc5fd16762d0c59a8d09135634bc9dc547992b61c12a3bc83b0faa0bda875d0eb16854e268dc85be9a774e245ca4b6f9a762dbaa3acae908662c2aa39c48d0e190bde17b85df14dd518e1de83bb0025516e2ef880c97170c245c5544da60a06bc8a95433895e0fcc38c8503283531f663e8814920f241c45d542fa372155a9f0c44107e54de6330865f0686022449a8965008202140438943003a15d49bc53bba6561c129dccb2d15ce2cec59a8e090c222c229d0c5bf0b7605442518070a6f336dc91553598e4e35bc384932b8b8e332a972c159172a400472752cb916e3aca5b3cb6701110bde17b883aa57f2fcc72251c9a73e350a8a9c0111e3d0bde6b982f6a1ef14946bd50e98ee63baa865c30121ed40d63cd90349c734c1471c4e4f8bba4e82711c09f0ae936c625687990e310bde17b86db28890bde17b85fd0db21b6c0d48e4f21d2432c2fe86130c2e388c52e8a21165e2a7c5708b2915e62c0c9658d810a4a261c4c282a318322fa45f98be118de01fc40988171dd2065c828887b1b6204448a985d51d9a1cd485c51539a0e1ffc0b580a7019943a65968ae7166a2c243c390d990a23192865c5db211718d42a74e918bb6153a711c7f1131a26144aa8be118de204c40b8c590f0e29844f18ae3160a2a847b884331c0e388c6614e4f8c220bda711c1970fc614c486c4d9d84060e5a5f7cba317dd0bde17b86db0352176c48e8b950b76153c2ab81570b1e15dc0858e231b3a2aa41a58a8e9c4746c434c820303f61edc25189769b3b1b6c74887f11b3a2a7c6d8c34b150936766ce8aa106962a1a6cec98517c226344aa8947213a081c1d083349b331e1c6d04d3b89520222693c4a900292fbe1a185748fbf307c1bf82c104e51ace42288b885ef) (ReplayFast.packedGroup 6 0x21047c283fd117d3c7e87e82fb29262e5468685bb12ee12b4335826f206a0dfc0ab8f1ea927393c1338b7f17160dfc4bb85b71d61523e8dc91f2a7c319a425793e086831f54a478340a92350bc038548985f643f4a44548f8352063474886f0a91b0bd47c252db8b7e343497b855703ce4b6a1a0c3412891147628e9478868320dc1a04f2180223c82953c4e30d4529d6a448e55254d22f6005880c8683063445e8341068e2a9c54b8a3d140226fc19e8349152229d484487f11532261c4c689850a4a30645f9895517c242ec5219487102d3e262ea8f88a9130dec1bc815128b5521e5f9904d06950d0641b8341289151e63a581a928794b2e8fa886286834b2c0c683410de20d1c5538a970fe226145f0898d12aa290c4c3904d17e62fa451e8a01137e17f42d0833d21762a449ef928918424f5c54c52898afe30bc08392890faa51e24cac669132951e62b6856f088a110408293c526c951de105879311b528de57d8405146e51be2658676a8b7099c038543d8e96129ca1bc5dd09b941365f98c2d0e8241348805425807200dc35353df8c96261c61691f5130a2f844c6895514862f545f98be91022066c46d86a3006e13bc96ed3d710ed3e061d688148ec3129c26e4341831a1bc495e8761163e0d047c092dd130e30b469c8e918b163a4269cc3f51a720b6a7c0caa116522c7c95e87f1130a2f847c08a27159e020417d8395253f0e848859099862229ce1478a729f031fc44c28be115ea2cdc40b88130f2631644f18a2514c2261c6168bf3130247d41a5c06321310d063b08b29031a2c7c95e86f1106e1fc44c3898517c22cdc2fe8aa1253e26344aa8a43185a26045f98be90bfa278c5128a6115ea47d41a0834b15722a1c17c93df18424f5c7c08b04a7bf278c5128a610742204476386a3160a13bc9ebc60b16c2218c9bac5d5206e1ffa8fac4050e8219da3b0c18d26ea2a7c58e91f5192e4f5c597876101014f5e4ef8a2114ba30b45f98bcf1416378466881ef098e05bc64a88d8a3eb2c7495e85a10fe2261c9eb8837165d1d861d08efd271a0be41ca910b182605443b08a6f23ea2e1a9ebc72d13be29746168bf312b62f3c5058de119a20a1c0f684c702de21a402f88bb12124e045d4870b0f1e0e1c12d538189d6410a9bac78725960d1c9ba8d4e9d83204c4d4895b17e626ac6e09139179e282c6688ba9098e0a1c0b784e91d82410a9bac837147a26fc55387f1263b261c4c68985185a2fcc4aa8be1179e282c6f08cd119f6290c84e8287098e05bc7fa5311985a2fcc43c4891920622dc44852cb831a22f295fc4d905b54a7e2c585db253e153a903c19f02e60712448c891000a125c382870d0e623ff28edc4ef033621da8a5c95b17e637849958ba898032474290858b0bb63aec3ea819f02e606a40e28483023e15425cec9a923b64afa53bc105088201022f5cd8705b2452c4d6455d80de481a1abd43d23d50bde59e914515a10a061a3834914e906360c69481050219743a782f70ab90a061408a77167e2d0c598818d29022ce43ba8653173a1b841008c0125961c8c5fe85eb2702507c1ab87f0a5972d0ca2d86990706002c2f493812596507c308809f17dd4bde06c8556a5972b5c56082ed2702184498885be98032e7414086e114ee2d0c9c0818d05ee2ff42f58151180146de1a48a8e973b0a04a2247098e9e15762ae8698850352040c682810e9e197434c87090abb1d3ca2d829b0e9e19740fd800b094e45f2140c281166a1c245698a77165a46dc41183a71b0e26ac4d689b11a5e25c442b8947040e0be42ae820126ba36bc5ce868d977e197c9c3455d96760634a4086f3154a0b643e487cd0e461424a2d838300160f642f484dd068a06cc2518bc5151607ec1878599024e03dc4bb4281a36e1c240c6948105f20a04100831519e20e740058bfd0bd21a6432f866127ae4e1c24f8331177e45946194281992a46dc17c818d05021d8c34690f886af1234a3c898685031c2453b947b20de4abc37991b710460634a40945b001617a428d84dd091a0a02142cd8715890a069c687f10ca6066c2fe85a1130e26344ad89550e0a1c341428cfb128e0a0415681d109de3f0c2ae88e906ae2914965825aa36f29dc4118709031a520498e8b2d16762b4c97b8b35157a0bb41d886e10ca62dac5739375135626a44d68d2f11a6256c4b882e70d4a38ac7a4842d0862084c8db872317fa1c142f5848d283d46de1008b3b14d228b44f585a10d3246c40528845120a125c382872b236e0d741c1945aa63b29dc384931ca79b32549d553cb95a22dac55d53ab9b0e4eba98ec7f1130a2f84a3d83a7275d1c2653b818d05ee1c8c3a7868117fa1a3441181510bd60e6417d8c131ca20dfc1d0931d04a24e9c00986130b8212349d58b2d166a42749e48708a75732549d59464a793257c4d653ab8bfa16fa988c12f28dd29de41b818da90229dc0c68b43168a2cfc98893ab04020be4678837107062ce49dcccbd1c894eae988818d28ee29dca458aa9168a2b5c59f8b3126b32ce49b787751c314c460c693109b53324c4ae4d618baa174c430418da90236a46b0818d05f20dc2950c65d095e50cc68692338b8a05e4808418d9b52063453b947705f22a946b0865d29023b4ca198bc5040607ec8be8977094e01c406a814f018603dc1a28a8a9ac3))) (q (q (ReplayFast.packedGroup 6 0x1fc44c6898512aa2f844a38cfb18ca33a2132c18d003e4af41a086e70b423fd413287f1130e26344c28a43185a25545f089ef146229b45978b3715d22bec56a9169128e33ec84e8cf3080633543988f009487261c5f98c2d21d24af411b8f0f179e33446f0828714853c3e4c38c2d21d24af45718cf319920a2483f4265803e063495e83410dce08dc3f88987131a26141328c2d12aa2f844f78a3114da2cbc59b8ae915f645a44a38cfb213a33cc2018cd50e623c3a132d0e9130e30b413285d523b61cb486f8cc914924c7457051db930e30b48fa85fd1c9e2e5453089e315c633cc664828910ca228c0f881c727422592132cbf31bc21ffc571838319e607ac1324ff5a57a09e43a391db13de28c45368b2f166e2ba457d8ad519e6100c3f88987131a2614616895517c233544a38cfb213a3c0615881c909de3fd47808f28a3b709e42d087f120ff4af411b898720fe290c874caf315ea29344e7931c9487261c6168a4321be33245248ae1263a2b8a521c5d5130e30b48fa898517c226344aa88d30e5a1fe453089e316522b8c567886110ca4f7c5218bbb116a228c7e381f105e60d6a83fcbf324753c3e15881c91fea3acc780cf0127e133a684e82b123b5217642e890f008e41fa3a3c2fb07224faa2a3c089096509965f48bf31bc22b8c57a840319d2151a00fc7d5003e1f6c13285fd031a00c40d488911c9e01c409a942b1261007e13281a90fb617f41a086e7046e36c400f87f1130e30b43a3916882cf1f9c295902d0392072c46d88110f260d8c1ad886702ce3c3a3a3cafb15d22cbc3258cf3051229b44f786f70f82168444892dd00e2132c0b087469b6346e49c485bb094e1edc2ab401f803e1fc209ac135125b19ac6d8803ba1d2004a018c01b0cd248da00fc7db068209940d485fd0dce08dc4488e4f00e23434496942b0bfa393c68681a9112201c43739427003e1f4c3358db105fa07cc37393c5037e3aec2cf80db0629007e4c28be1131a25544c38bf317d230b44be89350062250c01d801f12fe100c325904d148618244cc910105124f5aa13c1611c9e34344c28be1130e234c5f986f7283e4b1c2df9173025e0e9c03383872176361c3a0835f06ba1dcc15781d504ba4f1445d803b003e21a2874c79b278924b60b08987185a17f45618ac5138e291456684030c9641344cc9101051221a445281f1038e50ac49642658fb617f40c6834104ca2c943f88987130a2fcc5f08acb284e34341308d8721d224c2a13c5c7271d09963ed85fd031a09948e1c06f0bb624746869427266e4622132c265068217f468682e103fa0984a4987d31dd509860fe85bf258e02ec0aa80112386098493e871aa92700a401f824484cb171c65e8264a8f319a42578982a87b4d949c589f181a20c52132c5a1068208dc37387db04f24b741328669095e27c296ec9ef146229b45978ae915f62b54325840319e61fc47418d93130e26343f388d312aa40b40e481cb11b62044279879306c6065443b426583fa0b8413c85fd0b42358c150826504c250f4a3c85c5095a00440c4949325ba1fc2a49cc0515994b7696e8c0515894b76a49898d12aa192ca12898517c2290c4c38c2d17aa23f45f487fb0e82100c7e892dd27be3082a49cc05158551e617f80bb062d50f6602892c8fb71f543ed5169965e2ba48b48afaa5fb129c758515d8cd212bc6d8903508f5300617d915d00e1224628f943c8fbb0e4417088908fb717f41a087db0fba51e46004e639c9e47ca600c2fb291243f444880711c9e05446868b9506fe09bc160915f007a00fc5df83d09123099c0fe82a086831f541a0451d85f643f47314341906e0d040c68b230de216845a0851d259622442d092cb0bfa2cd4596878722962544173842918014b2e5968b350f0e29a44f58ec1102634c4173489195f2063455286f1031a2c8c5a08b350e5a2cb43c3914515a606345918b410bfa16841a7889129262c22448cb2d16462cd43c3835916822d743258a69145a27ac304860b0a4a22441d68b61116e4b2c12d8f7f03aa3e644a852cb8e5a1c1c8e6895d071e37049654891965a2cd43c38b230c9629a451692fd213a10144d589a91a5e231c4ad8947251a3dfc4488b60a9272cb459a87870afe452c2b68951289b10a417352e582ae40049c4524d9d2625dc334924c9807056418492e518060e04313826d00213a4e33583071d254a2618492e49e3f0eb41a5451d831a06a43788e910a3927563c884370d4514761a0818d16462cb428e86f0917f275446d451d95f21bdc5a0864b154a29a451689eb0b422d7428e8f1f15a644c4513912f0e8226ac4d485d51a5e017c432833912122af49448b09117e126c27487910d454a263089288917f192c29288e905ea0bcc42283fd086a22fa7e2c3bd0776454a78fc52128f243f4a448f1f0c2e184c8a9944d04da19ac3348b8b12ed147628e8b4115f217f45ae86f714d228b44f58f1f15a60e9c1c394930baa174c4319497135626a4697833928ee2af4a4a92891f89525e1d385fd14d228b461088150f262d84305833916124a2455e4b5d93022d7485d5495985a234c4c0886910c622ec5b0819506be44dc1ae549395a60e1c2fe86f70c9629a451689eb0b421ffc737899d132e13cc3c98dc123ea0ce455e92891612182c2928b61118a240c17a82f30936) (ReplayFast.packedGroup 6 0x6a48e18db086c3063400f8b27168a23644ce8ad700ce1d0c3a0838711aa2cc43258b4313e629c42d08afd00c62184432888911461f743788aeb046e33cc0f8800305e6072c1b047dd8dce510a3c4c18d003e23644ce87dd122e063400f889111b226745a28a230ffa05bc1c6895d16621e2400f8b43290a46da3c4c891168a0d3c593864b13e629c42d08afd0ba6218445a8901125a2ce4593864b16862aa43f88789131a2554946492d95fa2d145118b2716861b9c6638aea8f132d142e98b3914462c9c3258b430fe24b3c4c383fd0a723e6468181cd04b61c1c3858789092d245e5ca8d0d12e609bc1838e2706fe069c0a88e5712591f765a285c7112230143ee8ad691b3007c6498b4291232d145a18a23197d1f762f08e4f1cae1f74133915d0f321e6c5c5923d12e6055c443c30706fd1f76133915d1dd62e2c4b947db85820dea3e9c0c51a0d14ee6168d388a3b149455744f3891a094438644ef9cae1e6c74c4469802e038a1a0cd1f25890986a3f8aca82cf29342018fd0822f3ff466c401f906e06342d0801f022e059c59192cb1681059e2d0818d06821b9c00f811702ce14ec13092cd10a24b52130d2bd08d2297451089df15c22ca43f88987130a30b45f98be1122e09846f08cd102de2362234d2bd09de33d423484331c0e1fc40728987131a261461688fd12aa2f846378bd5069633ec61f88171ee22d9410383a1066a2ae2234cb0513a6294423444ef9396292457184698f0e204c760937082cf045c00f83410dce06340b3818d08d109863a18d03050e1ff20b3d47104c24af40b38ae116522bcc3968cc684c34c3c6a74167992a4af4409881718b21e1c3c98a61144a278c5718af50fe2261c6168166826b0c0c52f411786821b9c08b8ae7003e2cb40c68b230c9604d42778469161209845698a27135637046978d3918c61dcc2794117831a147400f83410dce1f0409a8adf163a287452c89db08d22c042198e070fe226344c288fd12aa2f846378f8b102e31646618f710f26065ca4187e310ce1a9c4438b65022e02c228ecc9504c2007c40b81350fe24e344c38c2d09de204c3b9864b1a7213ce2ed854f0aae038472b863525b511a62ed941f1ef611a2130c135068213bc13044698bb63fc21a5c09b012a2944219846884c308648dc9489180201c41ba942f0a3a0b6a09ac01f031a0d042798b2d16462d0457c834b15a604d44d48a26826b2be43258ad30dce2b9c2018c2d17e619dc3918a2713562494a368b090c22098409a434b96821b9c573834b124626a440988170ee60e84a44874b249a51b46018b08869708643738ae70c9633d42018c2d17e62eec8fa867705120d2c4d5892528da2c243088e62869729a451689eb1026205c3c9834a8baf245c3f1807e89e7007c27985d70fe226145f09349102d175e279801f031a175c3e987f1130a2f849c688168baf175c565416782ce33223e9c7d309e6007c1a086e709de1f740388161192a192c67a8813102e1e4c3ed8a2715891f6e325840319e61fc40128987131a30b482688fd12aa33247e894250e863abc3ed47dd992a09e43258cf51026205c3c98a270fb72b144e38a09148a1fc4a4389868fa713cc00f83410dce2b0c2ebcc95144d13ce00f87f1130a2f8440b83a1291213be3a581a91121059e3a19486803f06341a086e70b42007c5918ae702ce2cd42778af9165a1e1c5a0872d09e6451456944f3965a1e1c5a08ae70bfa175c4a889a918ca205458483a1251213cc8dc938927424e142dd855702ae25dc83887b7009a127c9bf44f3872207f467890ea89df2cb459a878716462d043968a69145a100c89e92d1141644ac277819b128a21dc5de82b1128d059e0b385fd06821b9c0c684f3237234342dd934d094e5242279c3410bfa059c279818d0e9a470a279c219291d059e3ea801f0fb617f40b38135806206a4727813482cf007c3ed8b4104f22b4c1a086e715ce06345918af908062cb43258a69145a27ac2fe82370b4209844ce89971b82376469788d1122e2eec0b3853f118e17541798fee82cf40b429481c90396236c40884f323ca06540b3426184f22b4c3738ae715f2100c53489eb046e2d7c686826100ce018c4bb874110d2071c77588a50ee607c46258d8684cb1f4c38d42198e9a1f7209ac89100e204d4a158976803f06341a086e7046e168400f92bd0432296450e8b1d259a2b7c58f87f1130e26344c2895b12aa2f844a38cfb213a0ac42778eb3085a066c4388903115a33640e8831f0429086600f818d257a0d0437382370b4208645188a6d165e2cdc574930f0fe2261c4c68985185a256c4aa8be1128e33ec84e82b109de3acc216819b10e222dc48188ad19b2074410a83b11ffa1cc413e86788433099400f818d06821fc495e8987185a34e43738219148646e44c28be1130e2fcc6168ce90e5a2f3c66881eb19bd33a62ab80df23cd290e3738987185a34e410c82e1130a2f844c38bf303fa290c3968cd119bf0e0c6788067275d290e5718b29131a2554a4285db009a153c2bb8b050866337c61f4219930e17f42eb874723724e245ca85bb274205440ab896500e2127c00982df043207cc2ab80df009a09122ebcbf3185a14dc2fe872d2296437c3c3878d14ba28842eb8ae084cb007c0c683410dce16841328a59143a2c749668adf163e)) (q (ReplayFast.packedGroup 6 0x256c4aa91c3167a2cbc5928b3722fe4bc45c08bab02fa28dc77f831b2086074410a88b11211470e787827123c92e4e78786eb0a2a09c498992bd23862cf45978b25166e1fc43ba8987131a256c4aa8eff1a9612345c951e5a6264af48e1d1c30b7612343f8898717e6476c3fe83871599476e5f9895b0ffa37e4382877500ce2b428e1c5c7197a48ea734c4451cd145fe56a8afb16162afc29282ed118945a695b8b3ca2bb3c3c13887670352023437585db123a162c874d3370aa109c600f84ad0f5a3c3c0468271218a20943b8829d053e023c67883c8a18b136c2dd4271895a007c3d6808f011a1c6438e87eb0cd6372c1388291276a1712845c3c32512021283fc177073d3a665668ab7070e3a62822c49f00e1410634293b50b7d40b62df8557034e4cda70dce1b0b7d3fd632e93051e5b1c6c6e58698941730b45f9895b1415290e2568a429e1f20c400f4f01870e2fcc469806706b61c8c7964eeb878a454a76aca5d06962922496c4c7050e05bc791853912593b0600980151261282e6f08a0b19a21cb45e78027098e0e0c0b7828706f2218412889010e0e41143854cfda082005467e4eb39bf22ae474cc2ed06b939960338aca9c4f18940d581a70b8a388e23a8e229c430f0474980869c374cdc2ab4dbb84ce332a691c669095e36ea66bc1591a462e2a665c71b0fd60e02649c06b285d287e315915e85cf03e401e418d8c4a161c9b280f908e905f64aa89710f02236c15387c8803f06341738b271662007c59f8b4302fa1bac3768ccb19ae177c5a18a1f0f1246da50fcb430b4233a456b8a1f0c2215fc70d87d51925287e57e8b27167e2ce43928b310c962d0c51a89f3161a3a3499d87f1080a0ff44c3898d130a291c4ad88e912aa31bc50f81cd05ea2f3475084969c3716642ef941f1c42134c0054ce9872a0bec51dcb39167e2c9c51d831099af06a459c87750bbe22f428d84dd091a36a477f4ccb82fa063400f86eb05ce2d0c3768ccb236d0b9e173818d003e1bb4375817d16462c745908ce9163e386c5c08207192a427466b83a1273a2ad470ec2fb065d33a66748d4f1b630d245414d6582b202225c3c29b052e091253ac64b1a0517a66c38c85155516d65b9880c85cf063400f86ed0b6a2cec6b28a8b14ea2e1c0be82e7166a1c94596877d0c9617a41ca8ad31b0e26ac4d48dc112b619e438281eb091a50a22f4c5e919e12e1e19d8abc8bd3007c0c6817d101a0f3459d8b350e4a1bac37681fd0486389c038863509a616ea173cb350e4a2cb43be864b145a27ac2d085c70bca17a45c38af9001607f46788abd21d642744d589a9135a3704697895b14ae42044b88cd505ce38ac38283dd108a1f1c2718905208529d62da8d65165a007c59d877d0c9605f40c686eb0bbe33a40368a75117a2b4c3918d871356370433c81eb1b6135960c6801f0dd61bb402485b5165a2cec3be864b02fa332c59a87251aca39941ca8ad31b0e26ac4d68dc11a5e25c470e4e6596762cd43928049165a192c40683cd290a166457c8e21161214947138cf1062243ac17593669c4f2cb432581eb03fa19e403889450a3613645de944d09053886a0f861109a61f549f5876a9acb177c0be4ccb9a9e33a22dac17d0bbe16d40c6801f0dd61bb46b287f1130e26144ad8be11c42208c6018e27072a2054957906f0bfa332c77f4e2790464af43f8898517c220343918d0303d633c49d993aa9c4306342da801f0dda1bac0be8d650fe226145f08987185a177c674806d117a1c8c53a8db103d607cc5dc938d102e17f468685bf029e43126d8c39d19e2502253ac5df00da22f403582fb14ea30048f982c104de184c30b917e9acb353c67492bd1aca002c95f800b0a3601242cc85df090636c440484dc9b63127c25184589acb177c406872313ee208c678831105f64f32674c5df16e606a4674880c9a9f166406d81c31cc933a62ef800b1012146c3b04cc7998e203266fc39514de331e18980db16e516d60be818d003e1bac2da86ec98970be47658d0b1d8e188c3138c328b6b16d42bf861125be3a422dac57f0c221f542ef941f196e16d46258c938fda15b468f83ef0cda077c6fd4c4b8afe18443ea85df0b7e507c9f084a7001622f43ab8b730f6e053c18b81f326c9300e1a48a888b6b18442ef85bf283e42242da8a5f104612345af8eff12be26b440a93ab0742442c537815117412d7e19e8ab894bf0cf455d45b58afe18443ea85df0b7e507c253800b0b6a1edc1894a439306523a49cd19f237124b65f987fd00c623a41c6891790ca073445181f085b71e2406f8ed505b646e246cc05f12721762448c26f03d11f7633581e882fb007c41d417b82f605f418947d59c424e2a2dac1fd27c24e2ca1e90f9002e19ac9098eeb27fe4ea2277caf707a62bea132cb0707a62c2a00fc8370b6a007c13286e715d62cc43088b0d168617f40c68b270c9613bc3f88987130a30b46378d391986422c74645b5803e5112277c6130c2e48f42e385b50bc2393c27788908f13164c19642dba33e0b6a378c86106c33b44941883c84cb20dc00f818d164e2d0c5a288d9133a1bc41c1826506c21ffc3fe85c70e4606a42ab80df236d09963c487d5168a0e0c6688b391a1a2e544b9826f0cd609923c4cd6516891bc646c899d003e2d140c6878915ae019c3918a2306c2) (ReplayFast.packedGroup 6 0x19c1c38fd3133a267ca1f8d6905ae37044b8895f04b230743e38a1b098213848218909114e07c20f3c1e71ef2454a0c6c67503193bae1f08f69118d06361388b231e1e2cec5a0873715a6007c0c68b710b7e04bc1f08abd0d670bb41c38067074649921f0d23f1dd620920c6c27116463c3c59d8b410e6e171c3fd9393133a265c4688b4116462cb459d8dc1183a2b4c37b864b070e4d9c0c68daf016b28b44f58abd05da0e8c1ae835b118e072c7e383e1016a1aca0c6cb4116462cb459d8dc1183a07ac1fa8ad30c961bb411b86eb145a27ac00f87eb0cd619a44128977258a02947278af904f20ff40c68ee705e645520c6c01f08ea06342004ee79dce2c229b3c2d30f023f4a9b2c76503f21a629b1c2030d314d7e5668ad1159e1dd4980cad119da2a4a96fd3370b894b4627f84b2a44f2aec19c8aa2a3cb08049ae5041873609da811cacb148e2b42759c08d26c53a661e288249b2f023400c84a902b61712378c29b02ee01c2138c2710ceb20ac00f410388ea19d408191088ceb4f8401e8474898f131ca37427783fa33c2138c27712ce09c478782772046365c378867525b60be46d787f10cbe261c5f98e7b23ca171c27f90411c474c2425946758fe2261c33a8bf3260251426cbc01f1e1e408c13b86f1104a0e846cb87f1130e19d45f988d31cf6171c2dd85bf091a04bc74c8eb30ca61c9c8ed4d9784e209dca408daf0d031a043428bc48de32b345688a93159e1dd43f882d9244d09de00f827129023c3c811827725b64b443b986e11b2e2cf44f78a3114da2cbc56a8ae9166e2bec6db86530fe22c2c4c3898d130a256c4b889551e92352c214842d0aea465ca1d848d0b7e286c38691110e5609640b086f09b6b13fc3dc4d9784e25204787902304ee4b6c3708d970fda388c10082fd05fe1a6496e87b908ae0b0c15e8db4a5bb140c27f83f30111388e00f8f0f204609dc96d8d970fda09c43708daf1c454b6e046808b0f71365e811827104ee197c3f58d9709fe4b7a6cbc6850fd6171499b831484ef09c437090231e1e007c13b8b3d165e2cdc3ba865315d236dc3f88b0b131a255435184290aea365c31d85830b7e02f46de93791b5d4b462ed8e1a84ef09c4370801f104a4b6c96e827725a13eb64ce806684ef069c04582712902408c3f685bf0b8e393c0ff82fd0d3209dc14c8faca63b07d40f452d184e21b8400f92db25ba52048118f0f0fda4c741e282c10576388c22b820105fa0bfc34c8db5810e0fcc251876d00d636d496885be9c47388c2f0863b1b6a365c04f85c49c4716ec2df809f1c4603046cb933b8b06042298ecc33079244245df52dd84e2408c787865f26f2283c6df8575259e4b740d3915f0b8a177425952dd8cbe1fac1d08f0f003e00441e2935f05da4b7496fc4b30bba4c2482052dda3ca17144cb812f11a24db296dc08d011e0f2496d808d011e36bc1e452db811e0234138902329023c3c330868504ee33c49ae930921a24cdc0c085bf00e24b462e38faca59f2b345688ac3158e36dc56752c58bb640b2811c01f20461ebc138865d1c4e520496792c4a507404438785e125054b3e8b992cb84063b82962c0111b5e506295fce4f0b7d408e00f82710cba52044128a370bc234343f685bf018227e481152b7930e2fcc03393d49c4f1eb42568e271c9e16ea94ec63b185d45ce72791730b754a0e0a585c0a333140c8cc4dbf817a36fc2e284d10b7d47963f586850b8a16ec99b85c70ffe0e0c18b4fad83fe1fc44c38bf323ca1ffc3408fac96ff0a3c5bf5233895e34349198030a49b07fc770523d891a286a91dc4451b2d47963fd87232187080434c4f2d8cba3cb27bcd3c527ea021a50dc653143519d633a8aba9c4f12b44c14a37a0223fd24a0d3bb0ff524b625689b884e31fc44968b2f164a192c00f8f0f04e21bb44c3898d185a255469c8b2f0c9625043b9881f0d461a942148207067a2afc51b92210f7128de3d78995247a42da4a0c825264248fc1e290b6925b3c3c4a0892d23c925065958b1d159a1cdc608492d803e28dc1388f0f0dd61bb4713881f0fe21ebc3b98237101e16844c3898d130a30b45f9895518de48ec496924d13b629645908acb16022bc49c78f870a4a018c2e985c700be34344a08f790312498c19880e51dd2183e861860ea49b1ebc3b9864b11b634e43518207085226547bc923da4c60cba91dc98d12aa261c5f992e10afe4f8423a8d971ef2041c2148c4117a9470e5c18291073d24b65ea892d130d2f5619e8ab4925b2fcc616864b17aa24b2713c01f146e09c478786ed046e209471391c30fe148de909812b1aee0f148845213834606ac09551c3904a261c5f991c3271e0cf42e38ab51a1a48fc1e28f78a3872fcc61685a10c962f5480f85c71a1a484c7bc83c5125b470c5f9892d203d484e5f9901f0b8e457a8e1c7a522bb1cdc033492d8c962fcc6168ad1148a446c60e87fd125a44027bcd17b1ef2019a713cf0f0dd61bb400f92e10afe4f8471384751b2e30cc884847705760f148f4818d03e6091280fc7fb0ffe0e1c88d4f798022004c80f89308f4b4ba43d28aba9cd3129c94e4b938f72209251bcf0f0dd6176c48e858b146e067c32384791d2128de2ed88b19ef2386a138cf0f0dda08dc37585a109be09c495e931322ba39a45c987730fe2261c4c68985185a)))) (q (q (q (ReplayFast.packedGroup 6 0x1494219895711c61594072820d0ce902de05f80b505ee1b7c36e948126e2168405b860d08622b6c57186531b3510c641184310a522b3c54991070e4e34bc4b793008a53208c21885290a562c149cb8d311b3d14ae49594508a531c9ca28443195a22ccc3299002816f02dc59f8ad726b22aa205bc2f91046336c05b89cb141a292456c8ac315b62b8c29286530e4e2e7440a90a307423b8c19789511dd902de66d8823016e2f1456389d3142a2bb454c8b050ca6367c4d589a9135a2e74697895b12e214ac2948cfb1efe286c7a488450862241424b4d9f902620547d28353076a3f0a5e2c433228a2b3c9718653219249341d08dc29257194c704895112aa2fcc4ad89ad1c8a3eac38340b790460be4391873f0e4e1cf45e28acf13c628945308aa115ea2c140fd937b0866360c88280e50aca249c495892512aa26ac7bf8c63102a1f9432a80b71e51336e4118b0716664ba457292c118ca194c92689510742370c474420d977e301c10383a11fd62e0205fc0b505ee1b7c36e948126e2522c05f820d1c462a9c55f9011067e499454640bf8cba3c3c95093a50fda162493f80bf0ae9083605a937105ee522c36f945d016a1b7436f948b2902388c8089265252a1df4391820d228a2b0a106c77d0dba499436f8f2d158e4b8c5498aab14f210cc1068cdb1b3e1aa269bc2fd1a6d4a565518abb067e2a22932c59b01b6070c9494f2d8efa4512711c65d0d3250cc10181fb22fa12b47118d8b010d388e3de8f2c85ef0bdc23ac0b508ea1ba43f98f0e88eb02d49b886ef0b0a11d42b687d5117e111422087ed243a19ac71189e0a43b4e1c4d9515f88062baa389c0b513f21ba49b882f90fda19a4a1c8ba3020a027c22a8bbf0b8a023411f82e9a66e4d72081c6ef016a16142b68441088a1f5423a92e1253a27e43f688bf020608c49c387130e2e0f2c16582e910870a5414b831685ef02d417b8afb161620bc5929371167a29b44f780b50b422d143be818d15d21ba4553884326262cdc9a48320831b149420193bd2256254439d87390319210e9b88b45253a4ae217bd37105ee4c4c89992b110862c9c7139144a26720bc05a484385ee4dc405a88430dd244d41e984ef15ca100c899513595fa2bac201933890874dc417b913510864bfa89ad37124ca4bfa17bc0b505ee2bc44178b010a4a4dc459080b5164e44d43748adf0866411e6c28d830c161df45658a59143a276c9ce8387228a361c7378dc30e7e1cf44d589a90baa34bc46988610d52411c1ad5135953a0ce494e8ab485ef02d441782f69afb0b5c7e9451195a22c1c97492c115122aec66d87a512450bde05a93890dd2192c9b892b1188a2c1c59f8a2914ca2bdc9748ae525820bdc2018f0915761e94176892312a226a47d49295277a44d43a085110f262dd2622c73707a62bf49928aea85ef4dc495880b527121ba43258b07167e2bdc9748ae52582100c9768387074e4934622859b243a27446be82f31b861dcc17b872322bd487617c80f701a22efc11f8314a2bf4c2438d892d05224872622c2f9009a27e43f68669262a4e448af80c50b8e341c622901ea62b0f3c10f8bbf170e4c5495f524d980e0394926538f894e4e2e2ee85baa71302d4417937127114ac69588ad6a7134a74a2e884387a6489a17bc64b160e2cfc4f38a2914ca2bdc17b913100ce1e4c3c8860b133a2d846e088c7108619da6ebc2f91bae2efc19781ab260a0f3a801caa315761e948014ec180223b02992d3251b594e1619c8abaa6ff508454b537983d603149ae52b1a5622b42932c3d324ca2cca9b8c839016935f67d488c71af9417606f859520b94db62bd8f0ea5db100c62482eb118a251448a8bbb19d6150a624c40306260c4406281eb18914b160ec803e9f7b3ef454c529d93f20be4a2a87ed220a19a49c352658f0e0be48a589511352251c84e820707420cba0c6cbe9031a343a926d00d0aca081c491832f05d623a20c6c18d0a8546562c08f0f985e15b404f88be9b372a545718ad915862ab42928d9b1b8d389e9668b269c232bd43c38afc974f177424f85ba8fd32e9c03342719a5e09c233acaa706ab0ce455f427198c63d520f3c2ed0c96149446187e91f52255420283fd0d461a94715843704262d9405b8b60831b05b446c40b59e1e09c405a818d16762b4c59a867503ce1b84573835516762cd45a08727165a1dd43298ad300ce267c4af8705091a35a6a0f88bf25390d565a08727165a1dd43298b0918ca10cc4a88bf312b61c14383848d06aa176c2dd435596822be42928e4506aa432245fc5bb232a1712384c38719da384440041e784e23c3c0c6867525d9063605a94810cba1c2405a948104e2007c0f387ad0f5e454c0c68d0d0b7e16ec0aa814b094e25dc03881f91dc1063613880b5290219740c68daf2819079e1388b41016a1974569801f117e34345b885bf0b760f8409784a7157a1acc39181e6917f02d4a40818d04e202d432e801f281a389c1f0418da49a393a05acf0f0dda08dc1388ad31676007c2d08d690cea09c40c686f7165a2c8c3258f0f15a62cec5a0873700ce0e1c4ce899726ce37044688c1d0cee02d400f87af0f5a454c1e38b2d164634bc3b982f9117d063600f8f0f04e22b4c2d08b3b0dda08dc0c68d69905635a28aac95912d535a65918b350e4a2cb43ba864b1682) (ReplayFast.packedGroup 6 0x4424914521b8306486a949cf672525394617d8e50841f195c10752838c2e4a0a97fc06f26a14bde29b937aa4f3006c93c528d8ca64a328c6c01b2319465e3129196a36b0efc8da4e218f5e38825cec69d17394b862bb93e89383270468652a185fa4772680c6671a0146ae26d91aa9d1319847444ef784563bda742c66b1d094a561a79468a49b19849b2523389764e02906c2fd241912ae04784aaa08712ec8214ee58cb63b92869c3e921a5003614f800ca3fb218c4308b61107a083e3c0820f0d491e2e3c5821325d5367e32e874f0d26367c34a4475906a11d28cac3431b5d1e963d289a8a27b202472e800aa26b0fc43365133a7da2ada894ca7d06762aba883c4d30ed529de2c2856f14ee15b2719ce3315d911d605a8bf108e90cfe53e8aaf067e2a5a87dc20119e141fe0fd90fa9f8708048d38697081e47f26e5c4d70d2511d605a84751e5a372c55f4f2d867631b45464475816a11d46e5c2f918da1fd4378c6f1215511d623a882f107202d47968acd158a2b1c9718ad715563f0c6e5904786722a4a7e1c3ab15a21df440a89a917e6018c4ad89ab1a5e282452289c71cf62b3c2e987271c8a3e643298707071a0bc4177886910c222ec41e8ffd086a1aaa796c0b508ea20bc41c8f2d1b963f0a801c8b1156d3f0e63689dc9b97372c7dfc59718493cb67df8fab1dc64ba4746937b1e593b8e7d58f0b1046361c8a289ab0e4627fc17688c71dc619247fd4f0b95822ce4a0782ed1e153eae5988b291656208c7d54fbf95e62bf457b8af51c223eae39391449e932aac794c33b14f1372e32e8dca9e17194c80d4ee3918e194ca284de783f62ec26e5c2011ff62ec43a992329b3f4d046cdd4031b961c7a6a3ceb3104911d623a8d47105e45042148b25165e2b5441c8d97968a2cf428893e31885351e23a8afb165e02d42d0882f1072377c0c6447588ea16046a34475907213bc23a8b1d16422c042928d470b2e2b7c219882f208e2c9a4e5c8cb05da382c463835b1e4a1bfc109915088eb20e423a8acd105e4ac223ac4ef1072365c23a8b2b16062b8439b83870a4a100c5a380670baa174c4ce89971b822f844688ef10cee1f944178b311b064e347d2913106b6182c13e8ecc88eb02d423a87f50c76166c4e544759b2e20e405a882f18da11d26cbc5971a8f02d43fa4d1f95120cec55d44ef90722bcc57884ef105e2bf267ec1a10389336e2778af08de324fc189831526121bc2649c29b00e1272e17c85bf0fda24fc93e831328aa07f483f493f817605d4071493785d61f9c5cc8312919f192c20186e8816f24fc59540b5816a20d405b46e99f7e14fa27cc4031bcd0c8616c87252545067e3928320816f067c05a80b7290214a20cfd371016e02d42ed858d0a52067c7bd81a909b213e49e040b7a26602da081c339156d02de9b880b7165e2cc45668b2b016a040c59488230e4e1ba436f88ce8dd302d405b8acd165e040c5948af3163a24dc3748ae108064cc249bc0b7159a4dc45958b31165e040c59488230e4e233e70c8a9e82074dc405b80b502062adc46786dd0dbe2a7c4e59265067e2a12467c0b702062adc05a88b10dd2233c8ca8b02919f02dc5798b1d016a4dc45668b2f02062adc45886e915c2100c595873705da2cc452e8a2113be14947d48d830c9e19448a286b32262019c3c28195133a21c46ec88450152150a458c339153d040e9b880b7165e2cc45798acd1656297451089df016a1fbc18d948b163a1cdc0818b030a4a1c4c11b86e915c2100c8a2913100ce360c3c2860b133a21c45b08dc11bb2233c33b8543126e0d32389d48b2539040e9b8948b0e26040a23ccf0b18c5067e2ed8e9108f201a448e819f11612f1613283d309de2b94960913c927f2c1c57b8b2122522b92495d135164d06364f78a6d167a2c945748b0b031a144659e877d168911d632592b1188a144217bcb210efa2c9a138c08d27ed02de05a80b708ea520449580b7237211d4a4080b504063b842f186dd26da27d464986df05ee4dc45e280d9127e197c6cb869908ae1c8c725848d244e51443298a1b0eea25746978271272d27d633089f4978b080c93e919f0d31272ea4090111c4511d68998474927f0214044808719f911d605a8475016e4dc430680b50dd24dc449f8f7b269a06a42dd84110ee215348cf493f816a1ba49b69371192624fc4e592f705fe0364a1891b8927f26546cb845688eb0bdc05b80b526e21bbc23a860d13f214a40d48417081a11fc3b8829f053a41746a3892f127e0cfc4bd4b9d90461dd459c49cb93f250e217bc0b7016a0be417b94810dbe1a042ae91b912571fcc2a742f785f202d405b937105ee11d43f6892b0ece347c0d48c93139619b40f281df177e0cbc9ae83c701be042a4e5c2f90fda365c1f8925f117e301a495c2f913f24a744f686e9269a1fcc2aa80d9270e00fc5df42f785ee18363b3852b835214a62ed84318b1a153a17bc2f913f24a744f686e9269a50e497b80d9237207f49ae420da4ca404205bd133016d02fe009934e816f02d417b86df017e02dc5a2820d289d02de05b80bf016a0bdc36f9371041a51744119141085210c4a2887271a96255469789ad12de361c9af443196662a8c55d93032795083605a82f70dbe510205bc0bf016a0bdc36f86dd26e202dc59e8afb16162ba45a28b372732)) (q (ReplayFast.packedGroup 6 0x1ef40ab8d59288a06fc0d190111b7601c2a26c59b03825114740804f24265132a27cb950bba35b2a26c59b1d0220d4944892f1ae15116046808b0f7a055c32e8d590a46191c2f08e4f2022099c9d68ccaa883055c18083bd2002393c9d3543f967e1cdc593543d80da01ac3b84e119c222bcaa19c9e3144a2984437543193b6287452c886ea85f136c3b653c1808200f42ba45858b0a30929c9c0ff27823b1a870c2df043e09323edc7db06fd3c36870871c8d070bec3f68f0d0d0632bc0ef93bb0cbe5154539893f272550b640a8d31128d50ae08391089e8b0c1c7a25091a1223bf440b50919c524242a14c6df26f5509e5df8c33180d508669e82e4a24f171489385bea7ff0e8484e53f787563faa9fac301077643027f5cfeb19f54fb65958a9f27d31c9467653e796520d645505327956a2ae43928aba9033206477e88191c524c9a9f1c3bb077a42829f0c56d013e16ea9efcd5528f94f5e15e824ca79b03fc64e53cb89b2109a786c3011e1a03fc763862328c644129e0cc3306654eee01e803f06654ed63258c48a75f080418853ab8742094488550579bb2231c29f82f105de415a9d4d31113514e961df8134a72b0bc442250cba1962cc29c9c30f06fd4e265788af715fa2bd40cf8a96a703390459348199046206266bc15919ae43842e240f581a203d4061420d841a2bca9bfd2b91689438625390fc9c1f1d6c7074f778eea3d4a497c6610cbe438400e896512f224bc7bb8934a6db01b4035876ca6b3197417d81fb11214d46035820317654c6e17d90fd21fe0c4c101893f2629433e88e8972a1972d1459f8b3915822aa49b78b9d1ea74d144a78cec9ab319743a884a72806506c6ac90cf1ea617140ac9460a1171b7c8d3506385f643f487f83130406036c0384fc38d3206a434a4de39a7a005488490e32196378a7d5c0f706863732796d00104e52f4621a8bd09e170b4c3e44ee3807200d401b900c88df0f0c2374cdb99b60c240ac906288df055c2378e23811618ac6eb908a9c4316746124dd7895e11ea66dc7af04da388433484af0e41223e40b881307421e963b98e928dff452c4d4426584ca2c02350d3e7157d083666d8afc820711d430a85fd02062b1c5668ac515ae083441c8ad10efa204c4d5892528da3114561420d88ea18540a2c835159a2b5441c92b0820711d430a86130bfa1e9441a814516622cbc89791310b8e1c8c41c8fab0cba348ca0d84a71ec6080454f8dd70205051623a86150c2617f41068e230ca620e451389ab135224945f98145188a1a8498d946d29162c12350cc450fc62bb457b8d8515b10516711883908ea17f41068615144e26a44698bf30fca184c30b92951e16051452889d3161648ac6028067070e018c79582a30ba64db41ad41458bfa185451389ab124a194c3f1861328da3b8c35081451e5a2afa0a2d2950bfa289c4d489ab124a232c0a246a18dba1b7c7aa414591a62fcc3f28f2b0fc619242fe85a1180a019c1c380631e02171c2e9872306b60d743de8d2328361a5409782a3094e080c0fd86ff00e2021c45d88b501aa029417f80c3111e03940a2856900e61a84430915113853b8e5718b370dba3b8a711c20d08ea185430985fd1072289c4d589a9124a34bc5f98c451f864c6ca368b0b160e0e1c0338e450e46388c582531b95ca2ba41c380671c8a1c8c5718e239c4619749a0941a9f872bb457b935915b13cde36f8ffa9e1744a49bf89cb8b363a02106c4750c2a272c32486531672522ca2e86df26f63fec7e1820d0099272e23a861515fa3a3458685fd1072272c622948b221d31162cb898a93973c2c560945d0cba0bb436f8fc326a11e963d289cb106a2cba4e5cb1d08ea185459885fd22621cdc41c8b2a8f4b20d423a86150f4a2c34580883904c91e9623a86152702184c30b85fd0b4214943d286490fca192c32986550cae4af45928b2714b2276c50e8387225e44c41d38a270b8e174c2ea8723135626a46918bf311a63cac432886100be211444488b512c602944e5874512622ad43e0929d05fa07cc9ca47a5a702149423a86150c26185c2fe88390f4a311451389ab135a2494463897128da0bd41798f3713de28c45928ae9167a14446cb8597086e10d46128841154e243c16c8ced1ebf1f3439c850e9e6f289c4d48bf313562494850838726663cdc1628f5f177d311623a8615168a2c9c59f8387188a165c612929d26351e963d293891d522afc1e98ab4a7132d145938ac1070e1cdc176901b0ff94e0641a84750c2a2bf441c8cda9d530bb4754454984021b8434b907f234e103c2a4537b840241fc11ac24f04960ae411a4f37a4420be41988f3713da48727a8c65d1ea1358e17e80868f4b2cfc3d2947c926f2fa45f988e91ac624da9b8cced129e34ca9b6c86911761bfa9b2cbcb28d94d7e31c8d76a6b31df463153518a4a238447488e3135251b45138aeaa67f31ec016497d80220054009897ca673257c4614e718b321484738532590622cea4e5c3b1139543d67c390f48bd71ddc2f54683802e4c92340c6830d0142961e290a4a3ef149c8fb4b9d8f822e72928c30524a145c618291709fef026c7fb5331901e4cfa8bbc65d22ed49ae9358ab09b1f18246c74f09886e3c22992c30528591a0632d8680884b113c212531585f61f7a850c015214142963d990a4a453) (ReplayFast.packedGroup 6 0x35c432d86670cca0234047808925122e541e88ddd0da61ac48c246838d062bda7eec45122813eae59f8ced15513c36133874d0e35262e5e7898a9b7f2d146df8abe9ddf2b943bb8ae29c5f3bbc5934dbf8756281a6d6c46d0c8d35b627f84fb1a013566131837e99af159c6198ba50d75332e16487ba98031ddc392864d178b1c149e488149717100c56d403f807e010435e4b67802a004c9e0498b9de22b8a497c08f011a349c2dd48198d7a1ae416387ba8dff110c8c646838eee2bd2113c6bb044e078498391ba8acf1af47f986b888eb13fc27d86b888af1aec28186bc820720bc051861108ea16042b79141106a20e417d87ed07de040c2228c250d06115c0c6937f0ace432c9c08823190a1bfc9f3456785f61fb44fc8cd72871115e3f68c611b7e24ba081c61108ea0bec8a0858127c2027c2ee8e4f0b8a43f40ac831103ee0102051c0a3020504660718a8c814720e440c81190ace0e8422b80a3106a0dac865818d2702208ca3d89ad27ce25c49f687a587a60d64551429385262e2a22bc8350f4a262c5b384570ee12d9e2ee84a728ce447483283d1175a0b04a1c86690e41262e3d282fb178a19ac334943902b2335c3098617214241941608f0d0fb51e9632e8d59178a1d4c7278c0104da1c44a3383d08acf046440c82fb0146159c1c1839521fa0e440c6937f0f4a4ccc4cb8be1190a432a3d2c5dd26fe0634253911d13161c8c3d28b31167e2c9c554864b26e21dcc74989ed12e51e960c683ab16ce1ff42fe899727422f84a1c87a51029262e253911d25fa348ca1c40a3988a028a4a1c6530e0d0dae5978b45167a2a9c55f8b37190a34c49a2411990320bec0518597106a51044c5894307420eec9f186130a2a4a743da931306d6281c08c8b31167e2c9c5548b39173a31566768beba62225b208cc2fb28f626a45f993330ff60e0c2e38311062634ec32392c51e9e04645df4a07968a2c9459e8aa7033e2cda4a1c0a30b2e1fd44c5883505f60cbc198856721fa0e442ee851b0f7e100418a80f7023201a430990a1140e250c20584a30ece50da5e2d305275a0f44727861723e52d9e1d5851c887f10a47f5436b8a2a10fc693836a92ff192c5f5867692870c0413689ed070205647a28086926b197c3308086925718e404348199f7e028a3b0c65f0cc20222342cb67081e022231cc30918a916de868824e814720e4051456785f642641bc451d9c5e205a22bc29d21fd02de5ca826904be4e8404340a3820602dc31980a2821b197413390110e3d02de05186170bfa115c2b3810d221e20d41069313031a02dc13288190a3a14944d582fb0706249468a80e30622166c3fa86390dde090c6bb410d814617f422b8567106a1684106810d0b6e0994292818d28fa26ac4928d1501c6166c17d861713da108c31b86390fea35dc3778243062243fc1c187610e4614722dbcb31161a3a345758b3f164e330c88a8dac8acf115c05185fd0b420c042db910f106a0834132810d28ca26ac4d48dc1124a34bc5f9856710f24b522dbc30108ae028c30989ed106a4f8c6e685b90cd64474a1c456795ea2ca4a368ae28a3b51f44d589a9124a2fcc3fe91c888af028c2fe8457009a14746b98567221e208ca3289ab124a34bca1490cd272e1494a0a91331b0a514a28ec0a30a3a115c31a8caf0fea1a146e6451d8c6a3a0222bc0a30c2e166c740804f26be166c31c8fab0255109e31e869309a601c21bbc51d15610d06948870484cb099458140e3950a2a241e98a82816f2c2c5978b4515d22cdc2db8abe814720d42d080a3041a043405b818d01c64c4c4958d6d26661fec1c185c705f616ec18887ed03be44d2071cf4501c60c2466b87ec81c750e433484af1a1a177421389b9132a4b7422b40b786ee20d4051892b10464c4c2d0820d021a038c6e680b707420eec40a89a917e64ccc3fd83830b8e27842dd8d270cd902de6e6837701460d0441a892b0f6a0c042d0820d021a038c05b943903ca387205bc82326260fbc1f885bb0b8e02dc3fd899d133e34bc4b8893519da4b545e28a9e926b3f7431f836a86ef20d4051830113da3d14a1c81592512171425693e281470ddc2ee80a31a42418c98d4377972a028c6908ccb1b9a0ddc32f83a112ca250c49a897f26e625ca665c0a31a422e5466592678cbe35c2665c965128624d44bf897312f616de21993f686ef34841808dcd0cbe0d0c93340a38cba028c2f08e4f20224edc13393ad1a4212b42db84af19964a2404387bc814734345ca865d258e16fc8f98d2118c20ddc3a980a28c7b1a5c14e869281c720d4a2081570b42038c106818d021a18f44ec892b1ada1fec6ddc5c70b7d35b64cb8be1190b208c642463d81c620d46dd94450bba393c7a28267287243f45c5418d95821a8455b410d831a2cba071c8352882055c046944d1ada4e9c08683a10c7a517441180e28c7b055c04686df288a177472781ff25e504360ab9289021a06c431e85bea74f36ec7a28085061231826ddc08b011a375a6b6c835288251340ab808d1b765144a2e882328c20e84071c815135626a46978bf327324e9c2e385dd0bc2393c3ff8d6d01c60e0c17d8203062d5186a208157251204340d886410b7d51460ab808d0dbe511432085dd1c9e35b40ff810d03624bce2e292f30966197c34b544582ae16fa6ddc08d0116))) (q (q (ReplayFast.packedGroup 6 0x2c8c39b86b29ac734342dd85bf094e052c0aa8071202207e44bb4ba98d220d044178cdb1752338623791528d230d0430a85db1a1a247405e8ce11b6a02d46b685db1b6a0d0432e8daf0c2a16ec2538d0d16e2247470d8d630f5e1a426b1c3410bb62dc4417801128311a4632e8f7920221a440a78d63267936d61a086150b76129ca4794890ea645da6b6d17302aa1d4c0fc808499c30d042ed86151a1a247467081551a4f27e40424ce18c2a0d042ed8b7119c2336c682c33d1bc53386686934d1c3530360d3882497531eb42568bad25f92e8668685bf08aa06945ec4b97867a2ada498c7e706b91e7615b87e08683185405e85db0b76027c97086150bb616ec246882b017a20bc3ce8ae7166a2cb45a08b09264a194c3ba8727068238223cec6150bb616ec246882b017a1e74a4288311262479a521c34914f524c6345881d0ca61fc44c391db0e4e300a40ec34915091e7605e86151062521417d85db0b761e741c891e92406463c6da479d8c2a521448e8d4905f605440ab85db0b7601c424f91e924060efc8d6468b86922a3231ec2e103fa093a312cc0d0fe107e633081f90d2911ee1b78ba110190c9e3f88b9b220109a6183801304d24c341bc41dd8fe233844c340bd83ba02f4193862508f6176c940866316e216fc81681a70c52335a23dc0bd03ba1894940832713824d342ed93bf123a15dc0d590e8864f1e9c33186251256290c5cb9228844f189404784511a8e2e8c6b640bd83ba18949df891d25c202f40d28451089e06ec0209307261a387a0eec1dd0bb6185448e8b711a1a4a040d384531866431a0eec2270c2a077423d865b0fda0c9c2ed882b0fd216ea193c79d104a18f435d83270d151fa632d84751bda1a4c9b684268d5b33b4552468b904a351c345866519ad1a2e41283c91a8e0b1422986be8c7b02349d34221904a08841e28223237613ec35f42218792351c110462b8cca199c04241dd8bb611ec314865b0fda1b243618615044e20bc2dd85bf018240b470d882502961dcc0ee8085094601c44158db304061a64391940d0fe2261c4c68bf312e24c040338b3d19da2a9a0eec01b03ba4b4426986988c531a2c0d4447b9062176c4178615044e16ec2468f7b10564c4c23d87730a8e261c3f88b3516762c8c5a08ad30fd23bfa2a3d31317e6256c2a393331bf22ea47324547967a2cdc77f8b2488f740b441242218f66088435d937f0d7d089e6eb8831044e0a4e32d8d70844f1854113829303523dec68287668527089c41786f50c2a4b9449585db123a16ec5ca81571a4e0a4c18691b30a9e163c8f4430d9a4e12341868931043a1ec4827430d96de25944dd87731d810a4e14987ed0cce1ab42a3882509a64ab2149c3070619089e149863d1ef611ec314862b044e2ebc9a1879d0ace46ec4f29117010e05648c0463d8cb6105469093e10fd911ee495934d1ef611ea113c2930c5218ac76e82272686159c332865b276e4474043881c8527185449592e50c7a1e7441283c323761ac414984f58b762e549eb4293a37646e498f808902b2171427a84fb0d7e08b417087e1053e0a4a358c6650d6118f630a863d23554b96495831b24060efc18087b125ca378a8d5c92b105e176c48e85bb172a055c2468d2727ae089c8dd89650ee620ac760cec122a642dc6d48ba88c7b196c69086930c7a1fb48d593a127c30c2401f53d788ea199c5b753d1966a2c8c3968b40a793088493653c188861202983c8bf0966449c03691109baf2e343d386631e8a336c18492fd13764c1c6eb447b8cca1ac423d53b78bc6179488b87670352159a9d6c2fb072e0e44147837ea74f20940d391270b8a4e5e1f689e49a8f1ec46a3537f8cca114a9b9c6650fd94d7e18192aa9adb35b488f534584460b926b6cd271ada151a711c31b077e336c7a2908f1c454cb6697941ca6371fac1f953078c5218ac00a52fd8c521eb42568a430b8a19a46b24e239c46378a8bac65d22e93fcea108ff327ad402675983c918664022979c0d30aa924e62ca832d01be24e42ca8b5103521fd2343cf7b0e3a3dec3438720a58b1a1c0d45291a26a11d42e250e58f56439290bc7a9125947ce2298566a33b088c7fc8e0ca30b1ddc5828b4715c5445623a83ed0acd443e081911503513a1e90b89b29b4b1c8c349931292e718d482c49618f561c82498c01b0026114c3d98e86844f199c1838013261a1ecc113481d903a46ea495c3c122d51ac63d8844d0d7118e6417801d820625846b886650cce198c00e8157035e472200ec83900390c869e4870c803b040c6b886390d621b4c32d89610bfa0c848c2801c8643258430981030c721b443698d710fd617f400e815900221f6c4b081031ae2196c33185fd070620d4989910e803b196c33386651b4a467400e8973064224c231cc1031ae2198c333866512c218443098ddf08a618e46198ccb0d7d18e649591bb0d7e021c15f863892574f44161892aa393022c04283091e592ebe5d780129aab3554409518d87562afa89ac5010a0a1ae288ac4d92659443e6df910f0ff93cb67968380a21f26744cb8dc117c24cc4866cafd167e2ce45938ccf15d5428615f82c30d75377631a87f492c320e40818d710cc6196c41a93130cce19946ee944f1b4a021c042801d12f225cc49887bb12c246ec8a586d312da33b47904ddd8206) (ReplayFast.packedGroup 6 0x480c08b87f728d60c3605b808d1a762dbc33383070f6218544129127043a07cc36486d503d20c341ba92d891573fdc6e8415b906202dc30a88ab0f72056c68248ab816e341430a83c3251218ac6e68117016e34145af8831067a2aec65e868b82ae18546dd8d6e8443393c2dd90450b7d045e05b8615106220ac110811706ca303485b88ab0d164662455c6152642207e90184ff0a0650eca0f4117967a2cdc59787750ca628c44f780bd15f6168458587f10a4a2f7c4c3898d130a10dc21a895b12aa1a9408b8ad5067a22aa08bcb3d166e2cbc3ba8653017a1fc44c689550d4a081c4b891b9130e2c2c57d8bdf146227bc2d0834f022e344c55f41178ca61a9421a84370a4a256c4748fe11172241408b4221906220ac59e8b37017a2bec05b8615126a08841b28b69044e2ba485b87f1034a05544c38bd9185a492c66789f51649088641588312642088440f923512cd10960fd86948443185405e8afb264248fc85b8b9717421fc44c38347185a2a9c2128220972f46ac4b34935816e24d4415861524060c043d890b702ae2ea495f493590564c82495c615105620c42a3c7e90b89109636486d526262c946648ae8823f1c9c30a8bf312b635bc9958a1a816f022c30a8831105624d408f8b3516822cec3938365025e02dc56980670d66267c55e895f078a3a648b582c7165a45c450d848d223d02de49a882b023e2d044188b3b166a1c9c30a83c1125602dc70f8b2d133a267c3b986531a5e257c382848d283e50ec2148d4a86cb18542df817306c9047e49a882b1062022c30a8425078a3a643b982c722e22e5c08f911f205a123430a87f1130e4d2c2a3468ba1121a2a5cbc4250c2a3992212c935105620c48279321084a297c5af8727172e194c64b8bf323b639ec24685c7283d1096045808f0c2a10949838c2f0b0647a2874c65b24fd413e5af883114be20ac30a808b126a0f049448f8d08524c848278d4b12a22fcc05bc2fb016d413e30a892b172d3e3630a8bd9267615b249ac9350c2a3a6416383c5112d399674c82c71a2524d67c680bd105620c449a8af9166a2c2455e8b2d16822cec29286530e4e399456982ed2036019a732cf8d126a2cb459a883116761dd44158b410e4e194c30a82fb016e463c4cf895f0e0a12349c590fc926b3e3405e882b106224d4505ce65067a2aac4ff8c10926b43a4415861507824a247c680bd0b424be450589351ae1282e29283c1257a1fc44c38985067a2afc5208ab9156a282c17588c4816f18546b78e450b8e0e0c05b4f8d817a20ac418808b011e185449587b322d63a64162904f1f1a4c4c97e8af9166a2c2455e8ad316822c8c29282ed00ce193480d52fda6260cf455f8c111555485e1c38acf21aa2b2a862c6631a8a12b473990c5242d4bd61f68452864b039419252e591c615928cbc75d0fc1089e0468451044e127c8cb52e18cb61b0c35c5199a3323acc70f52db941e316c3494bdf97be1fc27f2c31b1fc943d60d581a702e62f625b3c01116cd35867c38d6121e936560f0822c9a8b4a043d38663078e35124cacd0d132a171c6ca4e659cca2cba956ca891546498e06891e4a4bf0f1c8c04d819b020d241e39181150941ce83991e4a49f199c4d942218d624cd441283c722fe47e411088bea453080434d504582a241128eccff70f8d22ae46282f505e6210400488ab1212336412b8347042944f6100913d19e146fe1478272a3730b5c39587c8a3673e9c60487c90f8e40e42af51ad878e4bd492f934ea2ab1c943bd825719da45545d5518185f246020ddcb57044646ac92781baa357088c936518181f60cc284ac039006a425450a517f844649528bbc039006a345c50a517384b61c2a8b1cb2115ca19342018cf3190e07ac8a5c0c520f5449e333821d08ad44762018c86a1df2b9c2018b229deb2fcc4698ef4a1d30cf45584ef5870e3bd2863c65b22c5047e0479307023e021a83acb212296325a732cb370ca63992839d3370b7d413e00c86650d8240b61f6911e9f1b196c8ec4f79806a37a2760c06715893a461fe8f8d179d39963f8917f1309386e36a90729adb2b946648b2088470fac2114d2795da2bdc56c8e0915e502f641880bc8fb3022c04792810cc6335a15bc7d9056e1c6a48ec223237d05ce6b685c482b70f0c412411f878a08941818336817b185405e891d0b16047c05d8fb8823f047c30a85db0b76129c41780bd1f1e20ac48e8d0d16e24624693815b22a64cdca4483bf282d056e04587af02b6021c33581729bc72a9c39b8aa29baf00348d741a9964a3104597415b8116336c0ad417380da01ac4dc8771095e4fea08fc0bd0bb618542c5891d1f1e20ac2dd87671bae37b40d4808d0a2a13ec323848902e6071408f8fb89baf3a4405e4db5a4c60cda6b6c4fb07da449a606d2db1819358e0fd90ee816f02dc83a4ba98786055c8004ba1966e19345924691809612122a8c6650cce021a1a0c5930aa102f641885db017a18545d480b50d220d044178db51ac618541a08ba90bb62dc46da882f0d2202f45d08b0910562d045738b2d16762b4c5918d6d0e6e1dcc9918955277936d61a0861517524e3c2ed8b71105e1a444158b41123a04bc6868ad322a61ebc1f08abd1ada19747bc87230d6535b641786910682176c5b8861510560f8455e8b41123a04bc59d8ba915a6)) (q (ReplayFast.packedGroup 6 0x1a4c1fa88c0827724ec45a888911a623a432a8657107a4d1c7928f130276183a0aac83114be02dc41581170cc64c8419e8aab0fe2261c5f9806716961c8c39b8ab5023f1b247fd411799b611bca0b40b782aa045c59a883110562cec5a08727016e047c0ee8ad3044e019c596892f133e18ec4af923d283d047e05b8365022e2cd44158b4110622cec0aa808d0c2a46640ac8f8d037610a4596811f12a2352a05bc117166a20ac5a0883116761c9c0b98b2d0eea062c55e80b7154a0b646768e191c2625b4569838312b639ac1288942816f045c0c58abd13d602f457c8b3502aa20c459d882b16822c240b98b2d02b61dd439384df011a28b430a85a1016e26744cf8dc11a5e257c50d8943091a07541108ad305ea0c3459192df23c9088608b80bd15f22cd40aa8831167620ac5a08b0902e62cb40ad87270eea062c55e80b7133e257c4a181d504a226746978e0915ce286c6e082eb09be18542d0834f077e4a241108b2323621a1410d931c844325c4880817d00ca410c483825a816f045c4158b41166a20c459d872702aa023405b8d6f00ce171c5698d3b274a2dba0c5c11710622cec59a8173165a1dd44158b410e4e062c7a98aa48317045c4f580bd15f22cd40aa8831167620ac5a08b0902e62cb40ad82ed15a60bbc17882eb0eea1c9c26f8a2d0b42062c4ce899f1b8234bc4af8a1b061a2c8c100831107220882186d10117a23a84821418b822e27ac53480bd15f22cd44188b3b10562d045848173165a056c17682ef05e228b47228b9700c60e3443088b5107a10d43ba87271a962544697895b12de250c15293ce82b71dd432985250e4e231c4ae899d02b505ce08b8b3510562d044188b3b0e4e02f40aa84df15f229a451686150f6220941d08173077e2b4c1c38067133a265c4d18dc111a2215c1868aa505b20f641a284f505ea062c6d98b2283171c9c033899f12e226746e08dd122aa062a27ac35d06b6095c0b1430d8f6245fc8d589408317333c3458cd50a1e06d45ba41638316058c79d417382aa0c340b99127022e50320b9c1550d6218543d888251d66045c4158b41017a20c459d8b3515f202dc4bb822109ea056403785c70c7618fc0b992911ade49ec892899d164612046e0881e861b045c55e830d06722a92345c72719aa3a444fd45478a123742186c1170c2a05543d888251d6602f457c8b0910562d044188b3b0d921b545918ae7168e171c1864155816e045c8a98b350c2a20c44158b3b16821c9c2a3836521ea04bc60681a502aa055c5ec8ad324961acc6588abc8a8f045c59a882b168220c459d8727017a2be405b8615161214943458ad300ce26742a38b2d0f72194c7754547822e20ac5a08b3510622cec393868b15a6019c4cf8971016e454c30a854707c21dcc35683c72469151e08b882b16822cd44188b3b0e4e02f4033899711a226741c38af91612149430a8abd05da0e8c35988c706b604bc3268703164625942a3468b817a045c57c8b090a4a1a2c05b811722a60f0c418861517251a2e08b882b168202f405b915310622cec59a868b133e257c4ce86150786055c3938af9104a1dcc4b2892b164619345d588c704a20bac1c04965933e25c44ce8dc119da2a9436486d512832c8c40fcccf15cd1b5e30a8ef48443185411044fb8e661cd4432415b8c2a250208bc0b70c2a20c40ad8365022e13ec36b8c0d16ce466484491e68daf18541138b67067a43d40d2815515722f64658924a89f70d9430a815716ce07745af411782b6045c05b86d706ca20c430a881f181a2d9c8cc9089125e18eca0f84fb0fe2261c5f9896515a20e1c9a5933292cb1c9c0338916925f185491d8f0e922f0d2453c481f86ca18541138b6721ea06940aa8c2f17b2160c9258cb123d11b5e0ad8615016e0d940ab8b6702b207747c684fb283e171c2258041022e20c43fb89f50dad077630a881e837711447f483bf1f19056e4188117016e056c48b8acf1bf20cf455c81dd03761fc44c38bf3180a171c497808d19421854839492f8f7248fc00a8011002625920ddc8311bf2077419e8ab923ce0d1c0dd8aa0922f056c4188117122e2b1c58383872771245e08b815b106202f405b8615122e2b4457b838706920cf41a38a8915762a8c49780b512ce077417c8aa3255a2ea24b3d1ad172524be3fb92350376088c8d6931316424ccc92a864d133a37046b6491782b6045c05b872712ce0d241a38c11122e32f43fb8831017a282c30a80b5174e02340338e7b14f22a4c96785c70a2a1664024892f20e6294a48bc52512ce20c430a8d47197a1c9c0338e4500c62e5c4e38a4514f22a4c1c681bb242e245c8114c118e4e02f46088ac4992f185432d8daf1a8d259e393833d0692304449ad17b14f2497c555415b8c2a056c49a896716521fc44c6895516be0d1c68983bf24062a84103821b25121dcc46d808924ce2c7a5cbc73d2091259e08b89351062259c5818b070fe2047c4c3496782b620c408b861512ce0cf41a38abb15460efc90193a525121dcc044926720e9259e08b815b09be24d419e8967077e344c65e8b9697531d848d34b978c2a4a246b78e450b8e0e0c0f18b6e92cf1c9c55b89c30eea36dc3f88987131a2fcc4b891d8926b056c3d8861524062d7c08b815b0c2a1ec49018831126a171c19e8cc1157524d630a815b0f62) (ReplayFast.packedGroup 6 0x2ac05488e90dfa47da5c0c005015247dc7e58a2f89d6126208ecd8b13ea35c45178415023a3c42314c6290a512dfe26b855296f716347dc4b75932e2f845014b718c722c6a5b7c6631ae12d9e68e892296970bf4955462b8cce18ac2a880892375294e4d980b91d0d288e74680431275287e8868abe94170dfc1bc81a720c927065578aed15fa38cc5778c311796205249dc93b07c22bb24ddcefb252a4f6a4cace8f157d25f65118b4492f32c3c58c872d162525de83b854312cf2ba42018b2492cb172c997494187562aca49dc3e11c2d20061c38800837b03ec0de80db024524d62a59390925f1b943fa492b8b8e43b2483c3071ab122fe9f58070914f15ec7eb8bb4903f165497947d9a00a2c6a217c739085d0f76101807085070f7421c423997721f24527828304723fba23bc477009d1ee630c92048daf196447446b1a01e037c405800b0d5b105c2ac468b8cc61b4c8ce4685a6f2150a312cced1aba361a259c475096510ee42688f50a4a3ba42b08de9000a10ea30acafd1d1a150a307c7f117ba30fa27acb3b165a2e0459a401f8086007a237c7f116810f86293852515fd0d9600d81f320fe327c0098365088a42c21e4c26516190d9601e810f061b07cc10d824a85d3196c3638692844f02ac0b58b7a839f0384035858d241d06ee07087f526ba0c4c34781850ab105fe070859502fe04b20c5c527163505ce2b780fd16cd05564178ad6823b19748088699040607ec8be84d100e100c65bf8030822f138438240f58a1e07c44538912817f2bf48af8b26817b43bc57c4043905e010a05bc0671c3226745508a9d152a370466740438c2a02f405b86f7017e27ac5168af90086023404787ad095a045c415882515a62d041d0883103762cec1e48b09070e089c292899d132e370446880f5165a522c591864b0e6e4d9c60e8677118e073496385c507fa0bd4727812f109209e41af88bb226d03d605b8043022e1eb44158615011e209404683c91062325c8624043817e20ac1748ad3168202f44188af9016e185402183e102aa056c0c5877322a60624a458b09165a0e1c59d8a6913d62c8c325873726ce4c8c3fe8b9112aa267460e86a31dce0734a464043817e02dc55e804322a603d408e817301fa4f0a08ec831017e20ac1748b4101ea503430a80b50086454c5698abd017a2be405b8b09023a209480a912103460cec54581cf0b7d079e0c091c2839f2c244158b410b8e18ec6028127133a03146ec8d06823b06241c38b3b0ee6073c5918d7d0239073e941865d1ff504765968b3b14d228b44f58b230e6e079a07ac04305d202dc30a9281202a448407a90ab185d03d605f82e9157a02dc3d38339154a010c30a9281202a2704331915306762a2c08e86bb043a26ec17f80f4823b02fc58480b7105618549408b4110622cec05e8af90daa1b245738b23168e171c50f4043817e20ac1748ad3157a0bb41d18b41017a02dc30a808b0f5e209436b8c33057623e419c8aa5039e02d40218173067640245458049023a3c3a021cb2d157a2be4584833b1516091c8048201008601248778bc915cd073e05f882b05d22b4c5a080b7017a0bb41d187af06722a9430a8825011630cc151838715f228b44f586f70cc61f6493693050daa2c8c87787230d661ff4097899d132e16fc6e08dd911a2171c33f867706b6073c3f1864f1f8e151445d80a910910ba605f80b719b6338209dc2030d2902fe05b8831105602fc08b813b15a20ba459e41bb8c2a35a209dc0b7017e04ec0dd82e98fe2261c5f98227980a171c5b841dd8a2a38c20ddc1bb016e02fc09d87f1130e30b408b808f011a185484783c9095a20c4a45911b15962ee40f582e90b8906ee05b80bf022e1854418882b027606ec047808d211e0f24256948b163a38f46ba41bb811e045c04686150f5a423c1e490c51ce646ac39192b70fe104ee4158117011a18542568349151a447c45f85bb01a2190431d8126822f12b43d68615175a398c2e294791ac902fe41880b70c2a045c0ad813b235a02fc1a49181151102fe00a80be827702dc08b813b031718540ad815502e6041c5b3413b8c2a02dc08b815b1c46055405a818b0376077409d82eb0fca088491f83c70ee60cbc10386248443442469e8bbe827708848bb861502b61bdc40785a106920d1c09d922b24be29fa09dc3870a4a1fc44c3898517e623a4637806700c619243258723027629647fd8a3c82772fcc7c38be90a4a302409d8d60844318540ad80bd12fa0f1c1a4918114f9077630a815b02aa36020ddc6151056056c0aa8b2f161642dc3f8898d130a255463781dd247e1dcc1e380bd10562bec2928a3114da18543528bdf0376081c214820b24a22654553813512f10776325948b164906ee91f8773078e06242928615101e16845e686a517be36ac10384291dd226540728db48317056c18d83491269056e3d78e9882ab4a041e28d44822f20c405b815514be20ac08b8615016a02f42d0815b02e622fc257833d037644243d78e1f18660aec0c58b4a837703f48f4418ba3d2093412380f903e600a20b9c615185e2f642bf863b1a1a11520adc6f7101e4c8419e8ab115562adc50289c314822abc1bb83870fe2261c4c6898517e6255463780671f0e35845cb80630e461cdc4808ab50cba04ec3f282f505e62f3441e849b086a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44563328667010918ae03683cd117915462a893970c5612ca3ddc44f13c9154627f87bb25a2022c2a89114a2430b14119511f8dbe447a08cc119151d409639f838d20492ede3258bb68f5f1eb43d78014a23f198493b4f258dbe31e479294288d7b0be417f924b0d79443624991cea213198c1608f3925ea258287cc95525a943d6588852715e543b6587852715e1438e586852d1635437e1d38ac882032a8454a92d31531030e0618084807b040401e418b83162bf2867cb030c022c427e6cfcd161d3e867d0896ea18b021400a91d5081e4b72707c6d91c1d0df65f988e70ffe16bc1c1812f06f942de550872d153942c63008d50a1571dcc4e2508f8cae23a40e986a69a8f351c53e507d8c02289a83acaa315264214550507395ca2b8ca25905e8d7b1af435c4f9789c23e5a836c0eb192d409e0268f598cb6080408f824f0532409a63ac5891eb203fc63a50278402409a6f3c01b0cc2379a827c41300e1412632d8201023e2ff440484c29af3196c6bc504585c61f82818c2fd05fe0212816c3a1182540a606a8084a0471d9409d446d88da4a92310c61f0c4140562cd8d2a87bb0f7418850098dbe4dec740869708fa0132310c62100290c261848084a00b4b944704ff78b1a3a023cdc7990f3600527f9c1a303420cda7e0cfc10ff53fa636a8dde9fb31dfc95387c6842f192c328821689cf1f047d58aa909ce37427ebca8915762c1c0758c709ab720544e289a90b962fcc58a8d5b161d35660468d5887f721041fd88629cf30bec1bf4dbd8e3613fc38f4d3b8f5239e21e0c2fb07822e347eb43c185f60c4c17d87db04da0de41dd8dbd0782022c05d8175127e34ec3088bb49faf0bec188831314e60de41bf81a7002a02ec0ba893f02ba15ec311929d23253e461dd906c9f1b03740c285529973165406f812896db2db48fc49058c960ff420280271a5e149c61e877d1886231ca12881303a626a44d688e712b625c47e585ad1f4e02cc27488451172241424c872525462eac65c82a49ea7074c32585c90b9a08e480e8f530cf508e639d82389ea7074c7f74cdd840e03945df46a1a0b2149c20182370f8219bc4178835168a0f244f78a6d151a2cbc3be864b0d4226ac6e088c70cee19ec0e6873b0e7233742e68fee99bb231c175840319b91a8640988150bfa0eac76586a099bb37046ec867b0a8a07ac66e4f3b95ca2ba456f83d315c13c962c2804c9e430dfc1bc81a707a13c3e3be90d69df718bc00a40d78b1a3a3c2a98f1101ae02126cccfa51842417c1ae835b032a09f46cc8b60972b34345ca80849deb0f4c9608c3e81ef20e407b94649dd727b404240f7860227b440b888f07424eec07b833086870be49ae8313136607dc1cf411b97da34a205cd07f05f24d7476c9105023602e49c384010686105434b4ed98cb6329c34a84d921f13b3e17c86810fd93af629390770a7e01fc06580c720f9221e137888687671e4c1d988149d674b3c5694ea185ca022c7f94e9d888610342404e99968244fc5a14e958cca113c748c56d0c323a425aac42116aa0212748c571174e15b2747d187243d3a360d086469d131a543498203083a01c2743c0e10be2154a73dca8f0eee2a1a2b3d1350acd38de3648e369ce71fec5a24e6ba1be276a67bd0770b9633da732c7a90f560052731c6b9047e1b0271ed213186537c692586c11be230ca35dc6bb08ae1eea6f8c1af1be138de32d91a68d3f1ddc59d40898a5a1a7a043cb0f1626291c58a4085810a022404380149c631fec300933e9c47088c3678df29c3f172c58d47a18f421e7c00a4e179f6215d2709c601163128ce2238a329be7198c7ec4de9968235545a142218b320124110422d83b208b26ddc0df0b1e3e726dac527224531c684b8bcb18611a7e3008c71212d0106220804084230bb446491510d3e084476788c49b571d1c2fb8a6e923b0f141e3891d002900fe02486e10402469c83f937b194e0bfc207803e9b47204c15a88169b3322dc4208141268d360629386011b4535f63008d989ad32b0486b8ab09acb0f1c00a4d59811e0f426a3c40314f53516582819f153134f632f87ec9a770bec0ae87db07a2307a691c2fb0fda3a5433480fd02ba4c52682c2fb072a341268ed21307a134168eb910a99c32ae46678ab499b72b7c3928ae2998338dc5784c9f8ba61ccc3fd4bc7808a520a1b2c52d0c023a742b083e30931088629086e7091100a65e3852d198610cc6bd860306c90056008822122a5004e47185628023004c008801520524424a1390e30fee00a419c8f20805320bc41c80150026004401494210dbe1b4ca1c4c979862180475e497b8a5a18046c24221802a004c008833d044225ea615c58b1f2130460358267233530362aa8bdd89ae37ca5ecc57f18550d960778b650d521a9c3c08ed88083161c02480fd01f20d940204bc985f2469a5d6c9671ee62c625d4c0fd01f22ebc01e4ba78ad606b42b34b938da60be461a924123391af68c586bc92c72d5c22782230d92196c22b91ab22e200fc1818cb11d1250aa477c0c501be150457e400d801a061433484d707d24b0c0384745882a155c00686988517348c867416b94aa010c538400597e62fa429390790ff614fc145816b0992212c02f888111de258c3a280cd000a02ac81884088e8b2fa4293853f0992239c2018745019a) (q (ReplayFast.packedGroup 6 0x1fcc2db40d585f2080418883831a6e02148f280d5018a010c4159309073e0d5c20f82910e3a1574418864917da1fc44c3898d17e625543538b2b165e39145944bed962e2be45a08bed20f13bae17c8ec701fe342c1e383c51d2e49a491289f5045e498c0424ed3888a161c2b94e4f83ea091412386e1009938d65a2851118fe20526c5c5270b920ffc6c94c8b8a4e17242608d928be303742f88c8a9aaf1b7c5f84d239026289c97d4d05803a2a2265cc0c520ed27362c689cc98ff46345a24b55818a03940944b51a26650542b18cc301d629ea19fc82f067d07a60fd81e88dbb362c775462596a22cfa19fcd73067e073c808433f8e9e226480887490e46197463f82f913760cfc36e86df28ba19d45aa8b7f24ca18942e59128867f32e43fa86750b360cfa65cc2011396402263fc74f11321d24391865d1da62fc46228c7f194b2cf45a28b0b165e2c644bd8ae898ff422c3fa859b1b5e0cfa5cfc345151d0cfe4dd945d067e2d542e592970c4b2c5454d8ac90efa18925bfd29715e52d5663e922716a71df48014b519fae2c524f8cb450a222f924e8cf4d1e8e021229cd0e50a7126d622b8ea0923f272409a808485a33e941688e34829f053c042491b83ea4ff244cc74f0e92010c41d88798cba362c3a98e4f0cba21e40428d0d095e4c6406b81030d8a42844b0487985fa318240fc30918c11ee62928c1886130c1c184459d881e4f0229cc0150f52329217fc57f0f7108462fe94648307060c2fb85e501b20a3c68241e58b663d0424c412d8fc61fec29c867681f3492493d40f78fd60ccc0f29104803b166c41a882f003902d63248d70803b2cfc00e80b502062c5457b8b3d0b96149c0968ae5165603dc2768b0705fe2aec2ce80f928fa4f7c89789a907062b4447382fb1f960c4c8fd812f01a239e444382671a46021207cc01d025a2b9405a8af702062c542938b3d0b9603dc17f8abb0b3a2cac59f84ed160e299451489e70bfa1814303856f01ca03e44e88d7115a239bc108879310e108466028e6f0422265a2cecb3f1656299451489e71666208ca3d8feb26d2271463e89a9085a0e3c7f084fa85ff0074595812d15ca02d457b8103162a2cfc07b84ed160e2cf417f82f9003a2cac0968ae5016a2bdc0818b15167e13b45838ec70b9644bc56883bd2726186476544ed8c024d9484b40f7967e02d457b801d02062c54293812d15ca2cac1d083a71fce301c56880e501fe2c1c21986010ad22f2c07b42ff8bfa3b2a05ac59501be155409680b5021e0bfc06f8595003a0fd427682fd065a1fd404284d70b3a0c641c1880b001a2cf4599898f1d022c822cec1fd048616260bf807089db037c2ca8ca3201e2d4c0fe808508223e3403842ff8b2a005c00c82ff103e27c4196820109ae2d52087c0df0b2a013c0bf8d57197206842768589021e417417f841d201e324c18a44ed997216546ab81a1103e41c408740b58b2a2d442ca87f5016a1a3c23bc0df26b902d641a882f164200740968477160e0fd45728b2b167e02d49898823225502d6096801d0b2a1fd459f8b3d1ef62c8423b8b0709da373405a447781fe229a05ac4770bfa180405a44ed93a2445c0698b7e88ef2b94595843315a20e9c89784770b8e517c58a44778a5a192c84b8d1b13560bac4928d2f0ad231fc77a43439ef6063c5cf8718844b0df44d4412d9c422a8c9c2801d22fe04b416d8b070b3a1fd41128b151ece2c84180882f167e180407b89a926224a7459942db8602167407f8ec7220a1ee4a31412d825a0b3e4178b3e825b489c2ce801d0fea04b458a822585b6040a096d17f0fee3d9c2ce8ad10fea04b45838601225e171c2e58af701be0d0c2ac847f02fd04b6407859d003a31e491380ff05f2342c19887b9220a08946fe94270ae611dc90940b5816a2c5200ec12d1bb2267448d8b91122a2f844178b3f23162c1c34e811114ca28a42cd8835167a26d457b92e91832405482c8b2115460b3c00e82fb162a21e430085cb212e0ebc27642cf9bb2267459090bb00c6247c42b891517c2299451489e715a2407c1d38387144e174c305886110c621b444c82cf012e0f624dac59b227e04b448a8c6f105e2cfc8c58b07133624e406f804f162a46c4094412d905e2cfc8c58b071336166c41a901520b22cf4590804f025a24e406f89b520ba32e46ab8b15222a0be49ae80e50c82403c0f58c970ab20e0c3b983f51ef6402c8aa412d9336166c82c804f202a2c8441a8b3d15ca20bc8c58b0715ee4ba42018d0f0a86172c0628b15025a04a400e81c303820d0c087801705fe26ca8d8c0e5186146b63318dcca33303e490c45898b12463e19686411aad462e2c49059154637c49c2517f906a2cf26f8c5891d962d64228917f035e37c43f59392a2ff27248bf4df18b122d642288ecb035e4e4c5d28303060a37c28bfd24b0ad632c266bc1af19ad34d63688d34a2f720e48bbc551106a1d9c2959176a2d738a48b58cfaa2ef15448b8c58d0fe945ae2fe842923dd457e2c69058a2ab3c7433f4a1796722c9c5a28a1719a1454e3d086bea27f165482c45518aa2040c89bc59b20b11bc619d8abe8aa31bc408190590da620e431a85970c7601348a180850b76010c25185508de3040c82c8043003a20d417f86350de144962cb804c8d7b0bf435e4c4d8086301c5df91651899) (ReplayFast.packedGroup 6 0x20c44be456b8ad6476c22780d90dae3bdc19746d7a3b6113c06c90bf0ad71fdc2b58223229d15ae8ed84510ad60054083844f01b20cca2b5d1db13b21c8c045856b0dae276436791d88daf114436b915b0c8615ba2b5d1db0456113c06c856b0665480e68081050656199436051fd8c32187400a51db93b247548eb91d98fee453a8ebc6cf04461afa8eac9d910721fdc4ec87a123aa4f42893c7f727a227643cf87f7229e0d2489390b3225219948e28c349c371fdc8c58e1b229d2f8e5f190d6a3331e8461986bea2b71e848ad801499ff1b342248cff23ae041c8cc51d7889215fc2b84e1b8e462764239c223238205743668e0d23f206ac00a87a10576438470d84730fc147563fb914f239e03ec61a51cf869244a28e4cb1d0e5a2ca2002c5cb00091be637c85aca3774f448dac83913b146663d087bb02091b5e2278451020e2ebc082456785de1b5a07ec5710ada03f48cc85669753113c2288ba896db03fc5b691f9089e03628d8d1b1163e1d0ca1951b18e6a1cb4a18519d8e5a1d0c5308fe11651020e3058082a32b2c143968b00a31b2bd43968af0a3172b8c3968adea29f4c4c8c5914f154d44ce89993d0a31742dc989914f868e20e49e8513390724c4a894ca870e5a2a0a0d2d129034a005a894d435034a006288fcaf51a522c4a88dc577200711442b6442189ae108262ccc590f2241aa7c6cff9065d30562c18b5897bb1e445eb4a09874226d660a87f09243181c490411d823a34345ee8aab023a26d46f88a790b0241647c649b594122b145618bdd25c62aac41c8ad10026047441a8ad51baa2b2c362865b18da29e40268f8d044626d461d48999132274401886949e531b4c17c919c97bb400c41c8ad1023a2f745048ac50da22b0c3628acb0806004c8a74bdd98da3ca24e8c66313a1282608e8bdd141244fc82ec99b021d40be8c38558941304745ee858d14112f7608e8629023a05fc82e858d26ba0be4189829b134e41646958205003644545ee842082ff269c17c913f08ee403c027829b02fe40ba82ec58d20b9445617c82291e91417608e85550c530be49af87ed0cca0212009c5c700262b142c686290a9d3d261978bbf0356042a314d05d023a004c562858d1e9220d43fa86c50da20be482c8a9308424c248078628a0bb3d2408e82f926e5411e17c8b8c9fc703646c64fd993f202127a4caab023a004c562858d20b2411a6efc38307b1004e08e80131a1b1b446ef4a09a0b22772009c11d0026160482c8a931a1a28245654d0d823a004c2c08ac30806343441a8ad50b962b243088fdd0ada113c3578c169a1b04742c09059152620e4568882f1d2a2b5c8188fe3171a2b3a009c11d1072171c00990590da6166c31a8835204e2b542e58ac922ee198c6868c17a0621fb2009cac3023a2a4c0098a09a02a18a2009ca93158e14dc971883915a2271c5228a091596100c41a882f15aa2b5c2ea85d32236360c0aa8b9112e2402433b930110c621843c28b612056182c70180ed002626ba0aac99f135a42ec7ec41458c12305a08ec145188a04740818ac9158a05547a4838320f2400a7a4cf4905f220e45688ac3023a040c5648145159a33c49d781fb152644141a28a79105e03fc56b897b158d05560aa899717c23d2441c8ad1023a040c5648145159a1df47878815158e0e842c083051d0229e47c6c34515253d267a4905d223d18a61a28a78837703643f6411d828a3e3432e882f15ae44a42c6883915a22b3417c89930fea06ec5618629159225ec08e8ac69f1b2b340a2858d10722b444178ad70efa20d456a911515260b6456793cf132625bc7c6932ca253445488fca9306722aaa88acff7028943165e491e520fe422e32f8084914f229c2aa4145905e051282ecacd105e400c41c859b1d024ac2808c94d10aa343a4dbc4c7136d402e8188316a0131cec0f78ef09f63342c7a6821f1f61400e41a8ad480f3149c2d785ad1702050c03c849897372e6c4fd4c9f80c6327c4308f1f20a220527f0d04d280d3f667c0886f1c070ebc7014f818f0a3e02002cbe9000a41da7ebc6650cce4e1a357c6af141d3e762bf8e908a47180489741f99f3a17bc06e8f1117fa3a3c0fc80d2828f00f40a380c289ef148c27b86190ad93e4650d85a50ff53e364b7896b1a5e2f846a58d09085217f42b64f4d8b063b2a48cc52712313bd622e853e847350948fe405d80ba08e274bc80f27bd2d462ad8b509c8b192c7ec42278046089a6bec6531af90a2e021828a9bf7192c9b84bed81b24f625d2d03124390af600d911e856f0af415b4ba386064f324e4c153239107a617e81e8905b0be48fd40a38086028a3b0c043236918be1808f90860b0be4763415da4b20366181815c810b0364042414d829a02120a3c1470109054e0a98084820b041404240cf819e0212069c0d301090346068808482b3056404240c18182021205dc0bb010905761828084814b029404240198032057200bc01702b9042600b81088217005c08540d585f20354317862d186620b206ac2f901aa1d84416c331139246523b0c3c7186503567758d3705f2023404780d5088a2fbc5d190c51bf6080411740d581aa04143b08dae8fe70d1455345b79536172c54b40d59dd60134047808d040e34dc17c83311d2e15bc2ba9225077e10a404f8ba5220a080418880d5105a))) (q (q (ReplayFast.packedGroup 6 0x405c00a91650b712e1e0628b7e8d7b198c3f690310d7a12bc227910f26352dfe1c186a096ef1e5c38d4b538eee3bfa55cc6d5196527fe490886d20a23f3a4b2c68f0406302c2aa8313082a40c2347c3150d1e0c622ffc5ff0c0621c24a7c6d5187525062198f8b16ed1d1685091490fc11a8617c83128d1f1fac3a290308bf317dc1cd85f88c83198484545f98bf217dc5fe82030c820c5c3f590310ceb105434c46418bee080c2fc8bfd0a9a1a64926908a8c3b0c243f645b78b9637522b5c7f510721bba124c1ff04910dae59e9053166d01a62c08e87016a013403491410ae2186430e863324ae0054809919105f21fd41b586ef045650147eb8d270d810dae10f9221057609140fe81f300e2104408240698b0201a43fa4291990a15ac4d440698b0202d4026806924ae15542a79187052214bc1b586290ddd0dae17c93eb170e087c10d935a8523160441a882f23260234357829102320cec0c64291889e305a034c0b51f760f9c2f684d5206201a430c86af0fd901a62c08e87176a33f403440b58b0231e405a832d20e2037c32086330bda4a4c7dd91ee816b31e42c08835003a20bc05a8e81202a4994027810306d604744a089bb28ba19d4350865d18ee0a440fd82030d1e0b9c03884a507e610a45a986750bd226ac4d48d2f17e632243548e5f070e271483c85b70f7b0ce45594291803a160441a80b51d0240549328103009e0dac41789411376517433a86a1067e0a4432e83110d3240c49a08b5b07ce500c8a086190f790a461c1839f04063b8414893410e3a1dcc4e285b7067235724a0c0ff180e342c9778e3c86d740542c08e81106a00744178c75020635cc1b586a1a196208c35085b716fe0b644a085cb25ce2abc72f8af50756478c39385a5178925065598b13279e253c6e346a18d422a4455b8ab913fe446495946a18756208c63e8727284502d663c8835105e2edc31c80b50da637c45b78dbf0d422bf405f896516351a8605a8df118f21b4c4178bb7003a515c3508aaf07562dbc9c446a18c721a842db85cb1282067c5b78b128d431cdc3fd899d1b821a845568b6f19c11a863fd899717c20eac82f8b6f284502d65db863905f631e441a801d022220bc377820d1d7a06346f18f3b07561a8405a8b1d161e0bdc2e58d5b18fa0e0c8da92a1062627b406840b58c7200741e9840316fe02d44d24de3968a2c9c59880bf1636192c6ccc5cb13492ede63c8835003a20bc08e8de30dde040c1068ebd031a0bb46cc8b45164e2bac5988b1b0e6e2eda6ccc11d105e378c41a8c790dde3af40c682ed041a040c00e81111e760e9c35083871ce2356c3be8b1d1442277c52e8b1119122dfc20187370ca2193c4cb8e9722aa2f844688d989d7b2e8c7d846a1906a16042ad8b250d422c62738c3a7070e356c3be8b1d16fe43726f1cc79105e1b4c6f8945d18f220bc6f889bb0da620d408e801d0222156c6f18ab5155a2a4450f8a41140a2afc55782d922ba1cdc2018fd3133a265c4d187830f0a370446888570cee0f643f2816306b9378e19c8a9d152a26fc51e8a01154e2a5c6f1915d0d66100c8989145133a06543c187851b822d8443b91e10ced386e75f8e089abb2acc2e58aae9a4f0b249b54c899622455c5794c4b8e4e4aca5accd2715e927662e58ebc932b3a942b4497d9b82376433b8543018e40aa495c6d31875225667686d79aba435a2b5cc2d17e619dc3fd83f51255007e3fb801f23750d2e296860301d2158a00fc9d90fee1b5c3f7834b2316456c2b592bd13b21fdc3f88987131a26145f9895517c2225400f86e718b225e485b89212152467244ac7f7229e0d24894834b231627643fb833d132a168e024830d0a421664738848b07ce03448e281288a631864930452f8c3a3fb21a5c34b1dee1fdc4be91b527a2456c3f8898517c214bc1d7909d102e181c4bc91c9225242245af452fa2b61fdc77b897d130a2f84673856b257a26344aa8bdd284a261c5f9834b0ab6386c8d88051071e018c3ff918d0ba221dc2bb8b5921210d2e77b87f712fa14bc22d856b236a4f448ad92bd1912386c8ca87f108663b8c4c3898d130a40fc78488fd12aa2f84637834b211e0acc96a8cfb1c0635ec7268b61015e240c420849b07f22252297c7f70a5e312c298897d008625e4293857723190ace35382b30d4514c62b592bd22b61fdc8da93d10a5e1fc44c68955130a2f844c38bf31c362f747ea8ce70a621ffc1c791b1075e205c8e485fd1e9a44a2298c7f7236a4f448ad856b257a14bc3f8898d12aa2f744c28be10b4625e47658fd48a5f15ac3fb91b527a2456c95e8c8913b21f048ca87f1086614b42978531131a26144bc88fd12aa2f84021834b284a318c353897d05662f747018ec910e2520c42f8349008d3f563fb91b5224e4f42765d089239d168e70d85d10b46368c40b83af2361312e3fb8fd5132a312c4bc8527231a2d663fb91b527a2116c2b5834922523b2c5ac907098971fdc8da93d10692312c89451c98fee46d41a493d09fab1fdc8da833d27a12d667ea8b589df718b477d519d8ad64af48ad94251912386c8d8919d251a2c7a8add1c90ad71fdc8dd87f70ad6449e19e8994a13f149c201909e8ad71fdc2b5914e9c371d043998b1e8ad715ac8ea8e1b08b6276436790b323ae19942298839224d3bde41889d88daf) (ReplayFast.packedGroup 6 0xb3a273c131059e19bc0348b0d07ea2bac343877322562dbc59841b587ea19bc575826d0d0e1dcc3d59354826320e459f8c45164e20d45a287371552116c4f98131172230b44cf896d09ce22aa098cd0d1662311441c8835146a27cc5388aa908b62c9c5a28b3f059e1bdc09882fb0e6e192c60e89810cee07ac0da87fd12570e0c18841b585f62aa459f82d9168a1cdc1678b3114e227cc51a899f134625c442b892b0f9e139c3b987810982143c486890f10da218c0c48161036a0e3c1ec834506720e8418a8a8f1582225c74980df01a208bc08180190c5d04c616c87370c9604741c380671c324d9c4ce899f132e1dfc6e0897111a230744c086770f9e07b4260850f121a243c45a886d10c609741d2813106bd2f2e17d86dd1d262df40d3801696fb0bec36e826f1706221a5b8c71b0e3e13fc2584b678b962a1e3008d548daf1b5c3e6493d86f20ef41dd80148b0b1f6c00a42cf80262ce4167899f12e216145548835167e2d14393892b99da2cfa2c2cb39059e267469785851d021b7c59f85970b3616048138aeb161a38245984585859e26746e08b39167e2c9c495858515d6333c0348afc92572ce41678b3f164e26746978dc11256416459f8fe915d6333c2c68afc92572c345988e091f7e2baa167c92b106a2d1459c8b270c9a0b3c57e858d0026503c17d893d23da4164575806926222cc4586895118c524f641a8b45167e24ac59c8b270e4a503c17d801317d63eaa495c835059e2bf42c68e811a560b3c57e858d21961a1676787f481d303a40738b62859f298459c8b3f0e4e1fdc29b892a8027089c167882f16722a1c3fb87270d0a2bf4009892b96ce39ca009c82f044e1a1457e8013059e24f459c899d1b8224ac55490590b36165c5759027199e38ba495c339105e089c560893d00261dcc63687f50b2e01344958c3a96cf503c2e58b70950f089c4178a61906a2d1248ec91d2469294e5b38f5a944b2b6c5858aed1baa2c02495cfdf1256088c65987eb065e0a54846497d810a0c4a41fc7eb0cce1994042924e859f089c16746bf8a4e3e62113c97d22fe02e64be80b90237007468f40b980261fd42c0868501721fdc98980130fea0be4341897d003a208c3b99115044e1afc111945514a6031408d8b150c7218ec626422792fa007441191150d0a4ba405c87f72626089c599880f1c5e193400987f505f21a0c2cb8eef009a114c201808f268a26cc062883e844f25f4599880f1c5e193400982f90d06208c3b9801b0cca27943dd844312564ba477789b3018a237205cc0130fea1a143fb897d003a208c3b98eb50cb646ac05c820308522fc45838a2507ce3694349936d22061a841c1839f0ffa18e44ce8227124a3932512c97d0d0a004c3fb8bf125d22c1c3fa85970c7618d441187731d6a10a483f87e90d06114c5308c07270e2dfc5124a619046196c3428683101e004c1d092ef0c72089c2e58c8f212d289607294350aca1704491822717e641e250bc67b0fd925f64be801318d925f63bb8835166e208c40780130d0a1a0c4be8aa120b2165c2c090271c5e45dc8c285cb044d25f64078c749067380c5e58d6a8d0b004c8b8467b8cca199c042462988523932295c0e5074231c2113cb150eee2c4a0cecc2d17d21a1433d404581d20672009c835127a1b140098043008a18a46054045927a1b1400980431c5e25f43b39313142e1ddc572804513f6100c2958af6808b253447f801312fa1ddc1138b07127a1b4c5518a1715ca341402286c5008638bc3b3852b0c22450434184291e0d089e4be8777127a004c3628767044e2b442958638844f25f43bb8d05142e2b9449e86d31546011400980430d8a38bc8d293130ece14ac2ad877714ca28a4326868325d2100c41f89fb1f5225345c882f310aa23fc4cf807f10661ff451f822692fb24f43628013008638bc9898767142e1b4c5998b3715c62a8459c87850f0614ac3418639080604744be8a87016a2c148c285d30baa37e489891550c1607bca19497d8c720474571840300862ce45508a6113c62894022897d160a18448a0842908ce2df447c497d88062d1c29285d30baa31dc4ce8dc112fa40244304c778a4a35847c3886d12fa3abc30592d6802724f43698013026f34141a28aa2802724f4362882f142e1b4c00987770c525172009c82f1c5e4c4c5998b3715422c4c59c87830f0a04dc3fd915d0ffa447c009838305f6403c63ac3451cf504de599882f16722b8c4ce899f132e3704492897117c2237c6e8850d18ea19dc33f81ef026e17444909432826f193c3f18a6113c628944909433109a2d844848f03093204dc2d84c75905e2ce4571840308ba2bd4726806916092e765ce8b30927b31d463b8823127931de4178b9c942f285c3688c7590460b3a50bc6d11046285c4178b38942f1b444118775127b20bc5984629967e2e7459886c51c5e1b443698b450c5231d461d82f9127a403c23b838303d6285a49ecb390c9a2bac59f8afd1446333c6248b91070624f263acaeb168a2ce459f806915fa333c2e58b911636267c31c940e98772a3c1a28aa88c532ce459f8b9d16621b14717864d0da22d143938de1265e267405f8dc10cf207ac314935c9817010c8bb945c976f163429587f4972b18a4a2a45b9860227b42dc45118a222cba2dccdcd1e8e2e540ac862f0b86)) (q (ReplayFast.packedGroup 6 0x1542db8ecd046e1fdc41c8a6508ca20bc538813307a6264c52c44658f96294441c8a650b6e2924039807500a601dc02880551d9a10cc04c8095013620bc538877d1f4e1b5c4b78a5511f6040c29483f508c91f2e41c8a6500e601d4029807700a201542db8ecd105e29c41e98a591cfe02d45ed46cb881a153a2dbc5b705f20ce452045b7859e014c03b805500ea014403985b728663634a18864d17a607ac04c809b177a1b2c53280130e4a3e843e54bd397a60c525f5c83914c92f4e5e98bdb868a28e25e9c5b7068e29a4029807700aa01d402880732866026404d899b01be20e45248a4d14ca004c3e6896f1b82333c52c86c51db12f2e5fa87f094bb026404d8a5c8b6f0b3c2db8bbd868a1fd42cd8a3894ef1d2453b48538806214c7e845b78b6e0d1c522c83514d116de53682cf00a60154039807500ee01442db94310132026c3658a650e6e1f3c4b68bf31489059e524858d02cd2916331833900ce29046e68a44973f20d45364879820e48e23ecc40d0aa916de36282cf868e29a2145c6630d8248e4199413b8cba04ea0fac663206504c609885d10b9e21a2098c7ff0ff60e3c3a0886881af01c48c38c28806300c47df803101ae1b7c41c82cf0cba3cdc19f9015204d035e09881f5151e00c406b87c1059e282c19d8ac083eb00c489b80d790722cfc06b810315fa20d46f140d78b1a1fd441a8b4501ae20e459f80310dbe1b4c59380691662192c586828b133a07d46e087d9151e307417580df03d60c52145c839167e1cdc16780310ffa45741c18ad725420bec4f6897c83eb20e401886df00d2035c59390e30da62cc43258997067616dc56041b5928a265c33c88270ff9035e0da8b2701ae21e40fa40d78062176c06b8b9f03eb20e416740d783ea07fc06b41b58a52176c2c680310cde45ec7bd92c728be3cf4a0f8011161a06d43918eb10515048e09181270b32013a5cfc65d1f852e1e57b8b7f8e6e2bc25bbcaf10b962c3a5b1ca2d13d62d8a5bad13519ad29de3318b7694d720e45344a5d8e6e254a52dcbd31da9282e3318f2893bf0be468590871d8d276e9c18edd0b85254e3f88bdb0f9d252683f890f8cbe03423eac5f914d51bc6328862585e62312271c64d10d2219445d884507be3bfc385877b04b50f064258865111a21141ef904a845703fc19b822b0782005225dd40525320cc21e0c5830a5d034e0698554844f2dd480f41df8756425a099cd0d0265064e3788a8c8267311422d8031020608340ef82270326204c4d589a9135a34bc5f988e712e20f044f78a3114da2a9c5928b19165e06a416c8ced09721f3439c873b09c6143c486890f10da218c2e681331f950f060318b97097629645878b1d13b63ffc87685cb204a1f347cb85ac832708343bb85110efa43d494b8b1113be29745108b1d0e6e064c25d4227841a00c4081801d162a2cf42e5912f023a1f54113862507820e0c94e8e968c4b040c00e929d0c491f5659e8031225e04745958aa31642007440983591aaa44e44d5818d07062ccc69786a10782236c1038f4e83bf077c09b44b9a8ee1e4c1d6895285b71d044a491f483bf17f4622820d0062040c2cb845b16e21f540ef82db252e2a7c58889df14ba288458e86070c0a1cdc25d899d133e265c6ec897111be33b46e8878510da2d84486850f080a12e48fb90f514150b6e622820d0062040c3be83d3161e2a742e582db0672063216dce6f023a040c53b82db14b6225c1d08d5b18fa0e0c1e0931283bf165c6228031165e4ae453b8b7f023a0b6c65781df1ae12dfe5928e431b2d2dc61e48fcd219e1804530c3d3163112ee1e98737252e1fea0c9cfc1132e237c2d787370ff6265c5f0899d1bb2204c40b8da30f06064c5b08903141612ec1fe8498941726942a280a91e0524167d78905135523be63d8d288a47172c29146259fce1892455c51b0832122a44dce6115d91bfe17c86ff206116de5758b0d166210cc5de8c6f19ca33742b241cf8e8a1c6a0c7c0df12c9062e83c8b8720ed00c6018813190722cfa018c0310b3630ea018c0310f820b3c0c78b27106a04c455485b703f60bf490683110316037c5cf418b8cba1a6400d8f6326823ac498440318f820b3c0c78b270cba16dc0e7818b0c723f0c0188c16839f073c747820312ca1a6420a808483172c6c0c78b27106a2aa45a28afd0316172c3fa86c5173e2cc43e08835168a04c457580b528ba2c3417c8433220a03942b2892317d22fcc4778b7f0ffd16de3e082cf031e2c9c554833f202a2e7a273c77313c9108e20a881e83cf226c04b418f94c21f0433787f702622bac5548737031e108c2738afd161a2d1c2e58b1b02060b3c33180bf023a51741c38e1922aa1dcc0f58cf103ce4d72273c7c1026202d461d44238b1a063c09887c1155219bca2e87f50dde05fc5cf418f82621f04575866f059e063c455866308462c342db84e7059e1fdc337852905f62f2c36e89ed00da01ac137877116e122ae3fb81310f821bbc8b88afd0c72378a273c6630f52139a2dbcafd0c72387c5a344e78ee61f041678aa905f61b7413782d91fa60e0c49e8a0a884719bc3e08aeb00d22bf431c818b0b6e2c6a0c7c1310cde063c2118d70831f0fd43e082cf02622bac39b87f70cde16340348b0d09ce099c13791870aa622ac598912b0ee6063c04248ab96de) (ReplayFast.packedGroup 6 0x264288947510a206a2019c03308c50146028813096c301445b14a7180a2436a271c0510066138a1e0c03300a20f022ffc03300a217fa002c051000903a6019805101d129b6019805120a927fe019805113fd0556019805102a929ae0288033221929a602880331fc129960198051193d0176028805c94bb00cc0288f52885f014421743fb80a200cc1fd49d9806601444ec402980a200cc014436580a200cc1b2443b8066014421d4a5b8066014480e4a59806601445e34163806601440b14a5580a23fba528c033236529360288d6089f7014427d4a4980a23de211cc0510471291601990568abf00cc028855e86c300cc1b048d980a2236243bc051006621da520c03300a23c7a51ec0510066520a51cc03300a23aaa51ac033205528c6019805120a128b60288033204128a601980511f2928860288f84943b00cc7684a1980663c0a50ac0511e4521260198848801300cc004484180662102508c03300a23b12422c033108920f6019883c941b00cc0288b6090e300cc028887090db0144019886c909b00cc028884c90cf00cc028886680fb00cc028807c90970144425486980a221a202fc05100bd2196028886490c70144431486180a22182502c05116c9280654f8a9d07a62a8a4fecd312779028e2ed80a2908f00cc42346918b321a424dcd187202525d67b48ad2925b2d0c5698b2d16462af43258ea88a731b543318538807340c401c47d9a3f601c201cc0d1062500de818859301be1f6201ac65f0ea212946cd4033806a28b401c8033006a28b401b89fd068e2804475c2f908c900de01a8349145900ce01a8a2d00660d244fe4033925a23ac5008a11006a28b401b8a21131a261447e8c6f212a161c5068033143a1b245b68039867a2812019c03300723c1a496c0350fe228b2475c035068e28b235bc61b16d1161e36a84490b0e03f201ac037144200d46868a0c806b20bc51a88eb12ea27f435b8037144244fc3e0845b125a285401a8939021e28640bf8c97235a004a4bac6b7006e28842c69059068a280235bc92d142a00cc01c8a1112ea1adc50e4975806e28844ba901513f925d622d80371442044402689750d8a20e41a28f59140125d650e892d142a284401980390d6f100c23388f718de1ada496c037144220e42c0892d14021fd436880b5068a27f2496c03720b22882487c6191e9923ee34b869b0fd6198432f876920520c5a437c75b1cb916de32f8dae806f00dc51685b7142a0d241a3833d13fa280475e8a048af315e46414037806e28744178a35107228a41e988351461183e5c1826f238500de3c3860f140216dc50a8037007220e4514877d0d5225544d68815068a0ce41d089fd060a2812307c5b71aae28522dbc60f143214b401b8035007216dc516886f0ad2249c4aa86a9105e28d43be88eb907228a22dbc5b70c1f23ac5168035007223ec506860f1a2e284247dc037006a00e43f8898d130a255463786a70fc635ea307c8eb145a00dc01c8f8f0c1e2872475c043146a1a7401b80330072040c2c685290bb60fd441c8a290efa1aa44ab88ff106a28c41e98a1d1e2a119c506486f8c021e1e41780308d6f156c84a45b7943214b45bc8f9a81a7198432f80d288c70bbc9ca440987be23ac48184090e5a1262167d2ef079e0b24884416b85f2088c91a8c351ff23f5c18941538f0e3fac1f18bc4829309bc13381530292129403841678116023449e8f208137172c559833b150102667098b0a812b198c35c892d25ea26e2039c073157d01de35b8ea080eb1a5c1f38bb080e7359c55a40558ba63a8a029c03123da3cea010c051004200cc437405180a6014402a807300ea01dc2db8a6901323b3447d8a6d02ce29540b58103012a29247c78a39121d02560b38a550b6e29a404c81030a520fd42c6897514a201cc03a805300ee014402a8ecd059e28f404a809b0866118c47c8c2d1d021fd4a18864b1a71059e039807500a601dc028805501323b344ba8a510b6e29a44178a7102ce165c524897b17d528e62db8a6a82cf16dc534882f14e223ec536807300ea014c03b805100aa026476682cf147a3a04a18883902cd25d62db8a6900e601d4029807700a2015404c8ecd059e28f44178835107216045388a6d14ca3a041e99430921f50c40b3c3d314c902662db8a69059e28f441c8a650da61fd447d8a6d013201dc03a807300aa014404d80530b36165c81394310e6e059c4ba87ce91f716dc52241f98b1e07e22fcc5f90aae107420a800b201522ae0a6807090a7172c68747cb8dc243122dbc5b7067a29022dbc5b7069228e236bc6e1179116de1678a3d1d7a0be423285b70f961b5c52c88531bce243c5e44853859e28f43648a5b0fe11f2e1678a3d05f211942db80c51d7a2944526852500ee01d4039805500a2014c2cc80490fe2321c4c3898d07ea2fa44b88d070b8e1f2ca1888530dce1b545328ecd14ba3e9c3be8a6d105629c2429c05300aa01cc03a807700a20b3c51e859900921f2ca1880990136168c2458a650a36254c52e8723117a29b23e5c6e1115608048f5869a8b6f29341678a3d1d7a294403b807500e60154028805323ca50c436b85b726b91b5e5268853149116de0fe81f30b3201246a7812900e203948e2851b0816120c2148d1688cb037c65181fd24210b3e1678b9f00e601d4029807700a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3941d0852d237a26ac492856928ea11fc81746d198a21654368804f231d0cfe82e8c51014620bc5a2810f0dc64ae2051c0a3067e1b162c68d2a867f028c32d86c510720cfc31c8713151a276c44c87e9068a2a9c82c8ddd24a5276e0c98713a02a028a19fc0a3067e40540c9433f99ca2c2c57d882f168a026419f91bd135624947ad842901461b146368b570fe50cfe051865b105e2d149a48dcd18fd028e4178b2f014631fc4ed882f01462d146728c45067e040c5b2433f867e2edc6228839105e339465240a399d6028c2c68e810e25028e4178b4501464d246228ce5165e2c2c5748afb020613b404d4ceb905e2d140519349165e276e59b8c4519ca51d44178feb1689028e672882f01462d1404c8cea8147040c29480a3082a16e47a189da99d70c04597882f168a33ac4d58e2918c22cda675cce5188a34bc41c8c612731339641c85811d02311405a87f2994f47948824ca3857e3652117c1d9045d31561df8e9285fb0bf469f4a618eb6372a4fac8b71419272e393895d133a3e424cdc177034911f610086d30fea3d646538ca308fa04824bcc0670d6626742d488c6910b39a425385ba8f7b45843e18cc881a7106c0698c468f0f4714199476d910a21c2307c4470a2e122214ac24b052a09322d1c6e70b450af611a87f1162d08d6417809a841719ac307409b9396082c04d876c8417082c58787370469026e04d87bd1501026e15e80310136082c587883516320f4c588899b02fd1db63c382bd023a082c5878aef12f22b7420187bd150220d458c838722aa33ac3b649798f82026c41a81328f7b026c1a28a9a85a31e14168478781362a6c3de83830136082c41a89790f0e225c14d87be92f30af49778383023a026c105930905f21e1c539830f053626cc3df801b177e12c4693883904162c3c58c809b15362c543b887370e3a004c70c478781362a6c9ae80c5068a2a0406f876c857b082c15e8b0f106a2c640188839162a0f4c5b78b108edb2bbc1058b0f1632026c41c8b15026602d439b8add12761ff420192a913391b7e17d8313062229cc73c8167127e05d400b801901a10af617d820b161e2c4c41a89791632026c54d8839162a004c62a417f82fe043a0aac7831419026e41a8b1904162c3c41c8b150e6e1db415e882f0f0e2c440188aef0baa174c4eb86df20b216042cb8aff12762b740268d8302aa2e4477881eb1fbe026a3c3c82f00622c641058b0f07a6272a3b6c20b161e20bc2c68031107220d43b68b14857b20e415e8aef04162c3c58a882f0b1a20d4018876d96320f4c82c8b108dbf20e458a882f0062166c1058b0f20b220d45308b10857b08d415e8fbf15b90af615e89ca8d2f460c40a42bd857a082c5878581168e2bfa15ec20b161e24bc82c8b1521e62c4211ac8351631048636f82bd04023a0411a804d0242405418a927d063240c479b8697053e104c19f876c84171e1c10589cb90722c5215cc6610cb63392105c9cb05722a6c41a8b1913ae1f0416c859b1aba356c5888339188a1fd45598add016a16243408aff15de24ec70d90251626360c6c2833f0c16082c6c38815023a0e8470e89f520d1082e21989ab135237646978bf300fe4dd43548861041621b26aec9cb0efa40545884d5ba02a272e15c8a9b068a2a0215ccc451fee0af44e5804d107208d610086df0496093c15c8f5921a233c411a4d5790e222b410a4125838245340924d45838a399c41d4bc19e0a373c5e086cd0f3e2e9a69cc4331af929ae12b825514d51fce3f98a8c9a3f25bc4b58d2f17c245aa3d6c2710f5a3242686c3031e91341606c8105220916262ca818e88ff314420b847f0b1109c613883ce8d63164401b86b09017037c2fb880b24e133f63be889499cb197c8e280f699c30e847f54cdd83e64d7266bc2f9201d33460428552996735145804c7792062832347c0df04021a3a14cc41d18ed092614c8248995f01ac8cb82951765328e10090591b12152c3474c9f8db64312648c3c51ac9322628f84dc99071a647b6869a97eb0384320936300e10d4e10086e11e2d0c7e4368fb2855332443d0913b00290a9e36c8f1684ff03b441e423b8cd61c7a000c00103a3194c3be8353102626ac4d48d2f12b61a8c2748a1a800332546848da9054e3d940cd8871115a21344848a0d0efa286c4a18001133a267c6978971128e1f2418f81d104760852000c7fd0ff605bc13f84bd0b4a218c0008496854f194c3be82a7135a417c15482ad17ea4f3a153c77d12e225543e482a7128d276e0ac89da8d3f004c34f4c7b8cbe198406849498dc2252436b4c798ee646ac4114c3b860230ec00a486f840221bc87f4c778eb61a6a049c1a702ee0da40494c75a1fa1f6a626c16f142930ee1de8f2c9853007c3fd469f8d3e2cd260ecb4119a22c8a40fc415103e4a2a3c0c7811e151f7613787dc981725d44624c078e6a1ccc4304bf59c5a25b25f8c01518660b040f442e785ce15ba5f5c84510e12f6e71f8af297a720f44304bc79c6631c25dec403177619dc1448a54973f297461e4b7992a225545f989ad00c624845b6c86d10c122c645883ab16da2dc619c8a9896db0ce454d8a9509da2a5a5b2cb2f161631fc58c8ae909da2bea5b1ca9915362a7c551897b1529214654f83d31539118e5818b1120da2a120d4c3c90c022dc458a4131965e) (ReplayFast.packedGroup 6 0x20bc01888390cba02e4099860121ae26ac4d4892503162d42098cb0716062b6c53f877d026101ce2e58537127601cc694873715ca2c1c2018d2d21ad01ce4ce89971bb22f8494390d71715019641c81330fee14dc41780310ece01cc2c080b500ca08d40818639185e184482c811d0ada3f7435e844f017240c40b1856b133a26ac9998b6b0706287c08286a1243611a22b5c01f026614dc6e0898b03d610020b1c01f016e2c82032c133107201cc05a85810ece1fdc41780310a4e058c4ce899f132e37644b88be104f62b7c5908a8312ee01fc06582d120b22c7417b8fdb12423e04032943085a30d1454e427b826620e441780310a4e172c121905904f629ec1a28a9484f7172c6fa42438fee2e3c79d41638b9620e43b38d71203d01ce6d78072823723bc84b40738ece04cc3fb8537105e00c408d80730222166c11381030c72416408e89bb048614940b18ab513862ab450f8a910e6e100c5a38d8305a217542e9827a82c714dc4178639023a26ec12181330062058c19c8a9c84f714748aa860b03de2db20b1c73705da14941c3915d22624514359899d132e268c304860b0f0a058c6e088d10de2215c436835b06720f647aa889f04f607c4778424396e22ac2113c59b105e20e43fb822707922ac482c8b70844f08d42e5859b0fea20bc41c8133006218041138243135215ac84b8b4707562ab2121c2fb0b9614dc5f988e720f23f2c1c1812f0dbe0c443ed8c1f04863472039c11b105e1d9c09987f70a6e00c43ee82351276172c51280730c020eac40b8c71135603ac6ec8a831a8e4a1a3eec82f0ece20e429b80310c7204743ee801f017245123eec82f0a6e18e44dd811d020604cc08d876710721fdc01887dd156a287c39b851d228a17f43b987e88fbb14dc31c811d05da20bc4dd810302361d9c41c81330fee00c43ee87731e0226a440b85fd0fd3277404ac6d3110a02523eec82f0062451439b833b1505046e41c811a8ecf04cc6d7868b0a6e1fdc41c8121202a2772345c7f7026614dc41c8121105e00c408182350d16007405a88b1155a2adc4bd8ab083172fa45f9818a8d171fdc09988390a6e04844ee456b9f9a4aea163c1c101f604aa119c40313f504ce41787f70a6e20e42cb8c25026508c6118823322420b1c74944cd8b2e20bc6128839026511f601380230a890ffe41c847c86ab248c7ad433fa14a3bea16ac451240615d20b2ca39108d02a60548165028508460098d531851064e522887082633dfc16a89d881d320d404c40ad8b920ffc286848f0999026641c80e9105e02640998fbf0131028e20285c91a1d026e4d488e7135637642e6854102ca16ba04cc82f01d22bec0518b25168a27bc574896702620c6c0c9809b0a4e0d5408882f904222a9c0278839167a166c05a8b0b0132360c19f9009015a17242e6886310c215444d589a91bb224940ce85431e3628d22a8c9211b462832056c5271a1e24545f08c6f11be24846d18c310b5e02b4524433f8a4e251419f894c842304c41aa8211105e064c04d8ae901d22bec0518b25168a1a2c597864b107214446c080b5161514ee10d87dc86ab084409882f906aa1a2c3f9435582620be457480e915f620bc0c9809b0a4e028c4b38b25168a2cbc32593b5033a248c4a8832316161fcc1aa935d26ee10040c08469040e087c61f84291c2d0d563f9882f0326026c5a28ae901d22bec597813101462c944b385270c9606744918323161626a417c85810fea24bc11f851110b108461088aa7166e028c0748afb12ce2c944178b4510724c5a19fcc6f10aa30c45aa8542842304c41088ad527ea028c5d08b3701d22bec41781930136149c4b38b25168a0cfc597930f033a25444d488db040e4ffc70e433f826220e411186d3226e0134172421181462cdc0c980e915f6259c592882f168a084404c88391f5e2cf2108c131067e2a9c417819301462e840748afb0136149c4b38b25168a2e4c597930f033a25444d48c41085216048a0892f04210cfe11b834f014620bc5a293491072281a0c9c0e9020604c40c98a0b0aa1064e4178b4502620be40748103107218e40519349171a281a098c1930b3604c41aa9059154d076641c80b4826307640988aa683b308dc051856a826324bc0748afb105e040c04d852701462c94597864b168a2afc4f78b3d0a2238d44d589a9135a37046ec8d2f118e42044b88b9f175903a641c80a303b203a45ca8abf02620cec54641d98b1a4164074c1d9014620bc074845b067d03a629d8aa7105e028c5928b45165e076425c809b0c9614440988a8d13de1fa46208f7f0ece2c2c4ea8bd101d2325a3f4cb45165e12e459e82d90a22255469789ad12de3f6c4908ced0f9a21b439c8fb28ecf20bc5a280a31e761644098853b154e2cf416c92b900961444214856d0bfa204c4d6897119da1f34989850913d22fb2389c50f00be244a29dc82f014614ec368c45b00a514ee0ec80a3105e0cfe0348ca483b3028c0ec8767176d07664178b450146076479d8529081a3f645bd41d981462c94597882f0a22116c034852928ea0fd419f8dea8263028c59281d9227e2cbc325882f18a21b942888e2115d22d1405a8b0b02624ef4294853b12a10cfe3918bb683b31b44597882f067e16540518b4512720be406f8477013626cc0fb81d91a162efc44b8b0b0132)) (q (ReplayFast.packedGroup 6 0x8d458b834715360d245408d4f009227a43e0833d15660be40438ac906e22c64503882b1636417c6c38b130ee61df42da8b831622024455c4a0b86e22c6442cc235162e1fa41f0833d068e0d245598a9b150247941008239018a036c5fe8858933726145f0898d12aa266a503c235162e27a43e08371067a2c64559882b05f22c6c04390de93d30dc47e48b1493b743f420e8699061e155a4e5c5771d1d266e3be81450866318c35486571aad25de8518949886624e6436909b1479063e2c7818e926f0e540b542bd86e20af2365c6cb19a10af67e482bd163620ac49b48218b1618cc78a42bd857a2c442fe8b15046a354458b42bd857a08d458b833d068e2acc91a8a9a8c6f18dc3f04631860224f41e5c99b07010af641082bd058a023c0d78235162e18c449c83cb1a16202a49cc235162e0af41dd881e857b0e843108b1b0bfa306c15e4087846a2c5c1b8834706922c6454d8a81072a0c440f5820103fa37fc6638086926f0dc458c48eb8742417a455c2c9035e141400a44ab98b221da0a4c26d04ce052400a84a1095622aa458c74110c5226668092031c2d0dc61b887e98fd22bba442cbff19a11fa611a8b17068e0cf41a48a9b156623ac5404371846a2c5c1b8881e8d4b3e944368a4c86e31fdc1b88ac90a6e08d458b89d7068e0d241c38a9b15021fa457f893b110a2c3c3528b150b462b742018e8327e21fc45e585d3130e26145898c2d0de2388c74f8bbc910b08048f283570472217606288598d320fd464343718a6e08d458b82fb10b221745878201062a031419e834915662a0475e894904722bfc49d8add17921b6c3648c87162a2c441fa8db706e22c4a42ec235162e202c11a8b17103e044442c82370a6e08d458b89d71d7a2bfc49d86a5162a168c56e84030fe23a0c9f88987131a174c5f988fd2176218c42e4859846a2c5c1a38a9a903f0cf4559480b86922a02402c64b18b229a23fcd1fd1e9900fe370820104722f2401f47f38dc245d23f4c235162e0d1c19e8a9b1d7a2aca3eec3fd0ce600cc46246a5846a2c5c1a38235162e1cdc57f87f1130e2fcc0338ac917d21f741f0805513ae2a6c3f48861046a2c5c3f8898518de2f844c689550d4a2c6c7c08e030f7221b23f4c235162e1fc44c38bf321711f762ea903710091a9617d8043101e0efc9fa832f1c1a0cc431082070faa039441290f70ee62b7435288db0c921b5c3b347d59662010c5884767961e010c59347458a864fc406646e58f42431a36fd0a104e50cae1958ff88d7f1e5c3f046b1835a3a322fcc5f90a96190434c4595a0621b72196c64b187e0acc6ab410f821e277419680e9003a457c557432d8d7e03a4417858d10721fdc740818c821f1b7c35f8589065a417408786e30d6220bc0c6432d8d7e162455a80df0dbe1654372905915762adc325832d0aaa171c40583f5134a2afa36fcc510d7f2abc35ec01d01d11a2e5f988e71b91034e2c980d28ad710743ea447d8d7e2be223ac5271bb6200a1e0c20117fa002c26142d18cb629dc3cb874484f721b41c68860848717442e78f0f0efa26ac4d489ad1a5e2fcc46988e712e22f447bf8f8710c228e445a8901107a16cc17a8eb9268e12643fc84e10f8d08e663d927c844f1b6420d858b0a42084424581ff009508462c591871e29062e06d8c7b1765058e24785c90b5904ce4aa8d2f135a272ca3240e3a2f620bc0189465035247b403440b98b1a176c294881f1e2234840ac40b798c22bd2039c8390419019623a92f4803b04cc29b883900ca1fac05b859b003a02d43fa80b900e619ac334866301a2040c377927d044e08fc3c340b9816e166c3fa8065107204cc29b87f70cb60484340868a80e720bc0188839017202dc03287eb0a6e038c039810322f604c6333866501a2493a039c0b7026620e405a882f006201cc11a40e3803e20bc0188839017204cc05b80b50a6e451408e863916ee3f3410840b782660194071818b046a14dc31c811d0cc604c48bd882f006220e405c801f0c92058c7d68dc10cee100c05b8ae4831720bc018883900ca038c33180b90262007c694899717c2435c0c58a83195a4164168418b8a4e172c4178031026201940718663003e34a44ce8dd90a7e20e405c899717c2435c2018cab04f5038e4178031107204c409987f71e76038c29b8103046a0f040c589a912a2172c29380650c9215ac4ce8dd908fa25dc121807f0a7e032c0638b21163a0fdc3508fdb124208e22b5c537020608d40c589510b96149c4178031107204cc3fb8f3b00ca1fac324907918520e0c3358669062631249c38b1d177e0bdc66943c18ad620bc41c81310fee063429b8103046a172c293803102663cec07180650c9226744cb8dd9118e237c23e8977048601fc29f82ed05e20bbc0658b21163a0f04350c2d7204915ae4178031107204c409987f70a6e040c11a85270b9601943248937135206343f5907918520e0c33586690626031449f938712ee245446282ed023a307c1d090970792160494741318a6e019432d8103046a04c44ce907907061a82098c7f70a6e04cc41c81210ad6019432d8103046a197c330882f0062376469786a1070641e44cf89710d7a172c293847d1a0a04c45b146a180ca197c330865b0fd64ebc35e80f7270e1a8235ec0650cb61a2a2b5c53700ca196c08182350a4e) (ReplayFast.packedGroup 6 0x19bc27740119072040405c866f013202ec0398013002220bc41a80e3079227f4029418593ea096a008c0730026040405c8011021e20bc07487a50061040605c807301322ca441c8b2b0e4a37bc008810f105e03a40188c8517c20bec0da40b98fde02e44178a0a817303a4008810f075606144d589250202078c039801f1072004c05c41e380e6007c00e8011021e0eac40780bb013218e449d889b282201cc04c8e110c7202ec0088f6713810406008810f075606144d48bf3135634bc00e8099017601cc0f181010c722bbc4e78af515e62bb497387fb0ffa346c7158bc50ba20e341788a06820301cc008810f075606144d58d2f017602640808e4123da4b52080c011021e0eac0c281e3135602e605c858d1a5e004408780bb013201cc2c48e811326118c19c810083c701cc3f788390d3d061604c8073107251ea099c03310c902ee41c81850266026403980bb257a0044087882f01d200c49c0801f0521061609980bb013201cc008882f01d200c49c0801d26c104ce05d8133013220d441788390da201a2099c0bb01321af441780e90b021fdc497820c817702ec31c8087013201cc008810f030a20bc0748031003a20e457a8af325ce2a5c57b8e11026634ca0c2c09900223c9205dd2671a4202ec184857b00e609949c3855303c601ac0c287de83c709949c381e306cf367403842658af602645da85710a02208422a40bb8af6026469080bb286a15e445340998022099404c905d13b909968af80998d7a03a44178011021e00c431c8087013220e4008810f075601cc57a801315ee205439389ad12e241646768a96813320bc01883ab01d200742c0826480e735cc074801d106a20bc04c8b6f00e509962cd8bc715d9026604c8f4504ca0dd405d836725fe461a1b3cf4504ca0dd41b3426584ca02641b9837585f627b21b9c3090e2a18721a1c6330ad90996132837506121fac13383430e322d6c25289cd00e10d0e1ba830906860f9c1b9843086870994388837506121fac725931b081a03a43fb883906850dd604c8e9313da0dcc2c68cd086e70994133918686d314b4525856286cf02ec8f8426581323a4c13282fb13da02ec1c0426586ce099426d84d10e39099604c8367125209921b3c5530aae1644211868684cb02640f0d2ff00e102660088099105e356204cc01101320dd41b989ed1e8a056405d814d034e07841b482650e3a46a48d7807084cb12c486984d10aad078e2bd8c0c81330bec4f680111e8a35c47ec80c3035602640f081e306ce0c4a0f1ce790e3a46a487e41e18f5e419204cc7171cf243f426884cf0aad004604c801103c2176c2dc41e1802220d404c81e1132616443fa86e30c19078604c801106021fb42c68529258a1fd2008c82f002106a60f083cb03c5004600880e882430c044f68f45020902d61b480c2802300c404380990fde163400880b520b220e40d48897153a2c844d380691602048444a41a98d8a026205ac0b50132163474087f50d02373205ac09900221fdc0188087163a20e417b8b21016a2a740d48cfd19da0f2468f929d163d06a694e801e816b20e45908b1d006247b4029806912f60992008c66f01321fdc00880b507a62e540d44897a35a007a318c8fd14b106a600887f7016a0f4c018866f060220e40d4863116664ea4a3246318cde4a721e9c66f01321634018808723da416441c81a904ca14b43a39019230e18c205ac011006219bc04c858d06020f4c39b80b520b2433c3a391870c624af47da8be1036918c618089ed19a207cc29d40b58e6e00c41e987c1002219bc04387ef0c622c0c42880b5112918c63378b95013104868d6869e802319bc41c80990b1a14bc034853100220eec44b9427057e18c205ad29d0d3d026641780b50da6026400e8839024235cc106412186022e3405ac82f02421b4c04c801d152e28d441c80b5188a34d410640b5803a02d4522c34514f928d631c81210da6026400e803111362bd454b883915ee0b6439392a282430484369c7f701d1048641c81208aa33f6c2a841218242026400e93f5105e083482c86d3268a31b489241219d02165c41c8120943f04745694a0b80622d0a503c495091e2f4a27fce390e3e1c6c79084ff127927a63bd8f0a93b73a4c17d8c530e92276c38c8149183d275e3358a6693930c046e68b8d0cce19944e48105244a0cda45fc2f9001620b445f482985f2002c41683dc8d1319043448828903f198432d8c7b238a329a3f1c401066118b61828c9101fe18b476946738fc619cc643480b85f60efc4168c39034a0cc233ac86514b621fc3a242bd8cbe19d211ac45122a5021e11a8b17103e021c11a8b17057a3d34405485984ce37fa3f4c1eb03fa19e46ff84b78e4629ba1f0c50b0efe1f1a1b8d2750ad9021e1b88b19010e2164587408786e22c6404384b7001608d458b87e907c227a439c84050fe233bc643493383d60c62043c235162e1fa457f89e90f82282c3f8898517c2261c58783711632281c1f089d7067a24cc55986490fd60674043882b07fa2b2458d903b1f4a380c37888e910e20bd44224933846a2c5c3f48aff13d21f0450587f1130a2f844c38be9161e0dc458c8a0707c20cf41a38ab315360be40438ac9146a20ac50f8b1b15ba40ec7d28e03080621b44998e82946b171c6ff8d07073628960629270943f))) (q (q (ReplayFast.packedGroup 6 0x121439283748ebb2c143928b008be3330457b40698cce199417c91c523f201a2153d0471b5e196c418931284ff13343938484844f007c03341318e2e04c2108c52d113e228c43685ff0ac63d8413f420f887223c447a8841041e2132069c2110be21da40694211844e08443ae82a684cb239c2b38f9905e2281c13248e5997a41e2345c5cb0a4e1a2a3acc7590fe11d7e293901b20f11b96a35852888e730cc37240698cb601a2080c6cd05f22384199832f23820ca40d5865b0cca3f5c00a8ba506260eec23981010ebe4c22470c66704523e32272c7f1130e2fa42729039191621da262c7c9098a1f32080ce23020211cc8cf80710ede0e740b542358d9e088c11a46a78afe47f48ac8014858b342c162830480b3070c2f0864680071a9c1598d570006292202bc05900ad17ee32e89da84cb1f9c13242d18d860b42022c1b7008905264eb814880031c9c00040f9a79203e229dc65f0a75170e30c911a821b01ac08645a18b4217ea00bc5a1002d00662d08018896b168425a44b18b4212c20afc5a102bd021e2e180868b7716ec04345bf8b7e021a313d3f3010d05660ac8086829f053c04344a98952021a2f1c5e3010d179e2f380868297052c043415182a2021a0abc157010d17962f280868947128c04346238c4e021a30bc617010d184e30980868c23184404345e18bc2021a2efc5df010d17762ee80868bb7176c04344ad895a021a257c623010d127e24f8086894f12bc0434079894e021a02ec5cb00f1015e02b805c915727c423f42d18e920b42453c5cb1701026e293809a808b180c022489b8a5a34e23d6c2c90f59225e2968d7c90df4be42114851a2d211fa41fcbd506e9202e9858a0a865749ac247427384e6134206bc58b01ad010e021880a82c7149c0b140ad8e5202b2194c329065509c616482708f0f03643c3483b8db221ba0a3c0d9028d102626484088d231a4424048398efa250207cd1ab01f10fee01383fa906b009c52d4025804a29520eec59903b920be03793ac903f1fc42314303a3fa4d6a148c303052114ee818881e860f0c1c29d460f8d9a183a412c66117e1208636a891c8feb199492247ef860224f23efc65b107d17c62c985f08b3b1b1c2ce47a58cc2246a3b6c79f14651d4e3318d3a8e2f198c87247158cc62582388ca5f090904ee3a9813a83d319840f446f59936134208fc65b023d1bce5af84cc8ddf479c266446d87ce11b2376c84922251bae07f86ea87db012436a83ec8b83170404346eb844647e419a87eb01b2113c92288ab0ae917162e2808681631fc4219898518de3e2c05887910f261db2371c21b06690fb6111815d15720a548468e0c858303fc7a68c1523fa087c92e8cc505820b243f580d907da1c82369c65f0cc20412368cb3d08fe3544597401180223c6223ec01108f91b160088c1c8d7b004464146878022302a342c0111a891a0600889748c7300445b0460d802224b22f5c0111e9516e60088e988b3f00446f4459b80223aca27ac01109e902f600880bc8b2f00448774549802215222c8c0111f891636008940a8b1300447734581802243aa2bdc01119c515e600891788a530044a06450180224f72277c01124dd136e0088aa489a300444f544cd80222cd2247c011157912160088b3a88ff00445a0446f80222b9a231c011161110c6008859e8847004457c442180222a2a1ffc0110de50f4e0088b2c87970044375437580222c8a1b9c0110de90c2600886ec8523041c6464273804e273c74189d284cb16b42d88195228d094e74d852d015e3c4c47088e50b5d090e0428cd108421552032c0650d71078e296912283b3100c6c941bb8dce01242cc9006836b0044a0441a980222d0459a91cd1645069628d848482ff0c041df8331077e0c04021817f07960de20bfc30100860efc0bf81a5057e344a0d2cf2d04e601ac0d2417f8602010c1df81a91a250596008846e82931c6c0a48718826f188441241318c424a0208ec84d12d1043e0598495091e0592081c01113d62b4c59a81410272281a080c22302ba196c7c640e9802220ea071c0111a2a2c2204ec09d102502ee66d8ae4812b010c04340738e0e29ac38240698fd604c2029c2ed1c160d6c0eb88451472094c43840318e821d0c4d589a9142a249446981691262330a00ec64b20364572008c0e9003a1fdc4178031002204743f78053074e0e1c034807310720ffc82c897315ee2bc42c085970e6e451428e87730d3e226c331809480e703a400e882f0062040c579808700e616042cb8aed15b202e6219808880e703a400e87f7105e20e4740820c80d3014c074801d152e1fdc03484cd03b22912034c05301d2007454b89cf00220474417803115da0ce4087883915ee17ac57a904702062bcc043889b127602e2029c83900a601cc2c680e90fee20bc82c91ed1d0201a41e4407380a6163400891ed1d0201cc008811d01d220bc018858d00a63a0482c91ed010e0e9c84b89a917e626ac49287f71e76022419192c122ba2c7205cc77d048639ba04cc65b1d2a06ea029c0530132014c2c489dc8133163434240739f72176c9fc852880a7014c2c687f50dde00440bf8b9513b9014e2c680e90fee20bc01880111326269c09b885106720d14087811905f211dc80780df23460a6c23f85588027076c8df40118d7a1b4c00880990172) (ReplayFast.packedGroup 6 0x1ccc1e98423058634bc2e380110b7244cc0ed8265072224b4632846280d713341e988311416004423f87330e6a44cc0b8851909be171c0ed84d10e46034c36c84230b720b0c6ec806b0bba09942e38203072224b447d839708c60fd406285250a8901ae2e385b90db2023c035883b05c61f8428182fd89121204025841920c50b0e4ce89ab0d350afe29386531bb234bc46389d903a6251a12fc46f08c614b486b8601280105c6319817113990896312836080d701bc03585a082e30bf40b881bf106e11fc23184230b8e076c26682250bba09940ed84cd08fe0894407825f0b72004432d86c326a1097e18085912002055c00a825f21fa1fba112c52509a218048978a1f06021644112838f180e222415489a911ce0df42d785ad0dfa23a405981430312005415f832e8553368c4ff42258c022a1c3ff86f9132d05c60b881bf906e44ca0dcc665089e0fca0b8c83703b60bf42e384cd08fe0c8413281bf002a0aa441883d3141600442dc85911b8a03fc210863b0ada10a431f865305461ccc39a842309a21c8c1c0817105861e720b8ce6f0ca6149c399873507ba1aac0b88225102505c639a86050c0e01f443688bb180e3ff41c78063019606e44cf89a102e2257c2d5870c87bb149c4a88b790c0a0df21c0c4d10db21a8c2378b790c0a33d20dfc1db0b8e041c0df8831141600442dc83010b220cc20dfc1db020e062417e847f0b8e1334268838102c206fc0bc8c0703620e842c882d5143e282c1c38a3113890e06361865b0642099453085a08643171c037806b0b420c8431d852e86430254505847f0ab6133400a82a305520f4c00886530b720c042c8825f06f20e0c6aa89c50ffe0ebc4ce88771a5e41aa154c65b05510bf60ed87230bb617bc8c3913301a60bf42bb856f21ce14bc369832105531b0c154432188aa080c15e42fd81a60bf4231846f1062282c30088131356249419183d304063b7a17ec77305fa00444e642fd9af24d0c970428d9136118a132c5dd0bc201c20f4c1570c2e16fa0edc26513d61c8c17d82dd2266076c2ee85e121fa0f720edc72313d6099416e9133012a11fc17d8581099a282c4ed8423091e13440ed8d8d07a6004484e89ab135234bc5f98063180e38ac50e41db8e4627ac13282dd08fe09fc89982fb03d2076c062831705fa080c248801283d3133439189eb04ca0b7423f873504fe44cc04a82fb0b02282c1a789db0846123c268838321fa147c19081e91af2358c26e828d07a600442519369138a056417785d5070216fc6038c2307d322d4151825a83d302542c08a0b099a133c209808702b207ec0f48edf040e0f4c008942c864343f428f8095141609441b7828d099e021a146c4cd1af213741e98011091a194c190909c83b71c8c4f5826505ba11fc13f9133012a16042668a0b13b6108c24784d103b6175427d828d04a20fa46bc83d30022194c9b4909d006626a41ed895b104a1c34246808687d3133404a828d05f616041f488250fb6307c6ac8c23134d209617d815903f60c421f4c0951416123c26883db0cbe0fa41f3803318ce021c9b48ca302ae0f4c3619152851b0bec04a85811416123c268837902ce0dfc6ac882502b20f6c019936907a61b0c6bc83e72331076e39189eb04ca0b7423f827f22660bec04a828d03b60de40b3837f1ab22094248c15102b201c4251851f0543104c26e41db851a1c8c4f5826505ba11fc13f913305f609441508edf1af2076c0098151209e0562150c265012a11fc2c084cd1416276c211848f09a21242146c72313d6099416e847f04fe025489982fb0b02133450589db0846123c268828d04060a8476f825109230f4c008865326d242744e282ef05e226ac4d4838f1bb2256c60385450e1a240441e849120850b762ef8a6e84cb27ac4ed8423099a1c8c293826508fe0b7447a84851056282c2c0905f1356376453785c71bfe17cc1018b99072d0b76132883708fd0a3614682dd1e4127f64ec846e84cb1b944fe8a0b003e1c8c132811f0021099600f8723023e27f44ed84230b96149c4f5834f099a0f4c5058735091e13442c089c5102a0e3c4d48c07111209924fec83104fd27c62fe85be93d7264c2478a1f0d02276c211872313d627c476f8837106211fc1c384cd07a6194c1d18a0b0022427465a875f135626a42e3858911a618441ae89f5825e16fa4f8c48f143e0e8c34089db08461334391827f090a11fc4158a0b20be26ac4d488d30dca047c1e9865308fa16242ef8611101a3bcc2df49eb84021b924eec6110add276e4c986e50d1e06d2344c6db0d1127364188a0a93830cec21049a79bda17024c9d133106e23d24bac0d927dd25ce83f89de8d77088c35d492d86023734690892d0fb630ec2578bef0b8a111404f49698cc237da0c2c2ad0309258636983368d37290484e46898402319c344869a92830564061493d82b2021a2b5c56b105124ee395872910c124c615e80848b6f36cc2db8d04925f12342dd46f991be1be2496cd3d02b1004e73c87db0025022e045801302cd24a61ca8c13127e0c4a311d235186a1b3c11192ef020e349c5d787f5020912be31184af002924762dd9357010d1ec61808395201d125647387b1092a16b248dc43507fa294a3d8c8e711d23f2c1798a38867f42fc00a42d599221ec419f82d4854f20ac15348f5899a)) (q (ReplayFast.packedGroup 6 0x118c242872b04fe11fc47a84d10e4609d46c389ab135234bc2c488e705e622f420c84dd17a2123424f8601145109d626683d30ca601ac1158a0b0d3e01ec23184850e5609fc23f84d10483171c2ef860104bd08ae035827f105611fa06cc72303b601ac47a827f08fe01ec242831b1b660362087c5df0b750366231846f09be02342928537099a0f4c32987751c1210cc4ab89551b42238c4d685fd1056282c19180d90bbe04444068431245a361c3238a1f0a26474206cc7750ca610cc6d08e0912ae238c2b2819912aa26b486480af1f02292203dc53700d623d413f847f03b61334391807b0c3203645f7822b16ae043c2b6882b04824d04861424180d61ed43218506821f15fc087422b899a076c03588f504fe11fc03d80d90c32136c2ba81ff81fe06120dfc5c7207a177a06cc42908a2111422583d31056282c670846f07a6282c67d895711fe03640478723123e136c1ff890f08423cfc1fa86bd0d2608bc4b0407b80d623d413f847f03b61c8c415807b037e0af411586af065e1ed422a8c5b07fe006c34c8241047e07fc6e6833504ea041c1658014865f113c35a80d9065d08ae96d8963089e136c06c822b03090afea02833e857b10a44158a0b090a1334224857f08820f4c06c82bd0da60cdc2b782070bfa13d46988d08857b282c7f583a71b9a287a0dfc06b03b609fc23f882b14161a7c47a84cd037e136c1a28c15084106fe4158a0b182a2d5c1e981bf1356361c4098a1f0bfa2fbc6e641bf8a6e34bc1bf894680f701ac0ed827f08fe20ac5058537099a23d41d08ccb00f606fc15e83d3213a26ac69782bf128e30541bfc20705fb08049bb42bf89b60ffc4b98184857b196c36092031a023ce470b41bf80d6282c26688f503b61c8c2bf8c3707a642744d58d2f09ea081c08784db1a1606161a28420821f1b844b485710da63894082407b874220ac50584291fd60f4c2278fe280d7076c266806b06fe06fc41b847f0e6a061415e810f084620c403d410f9e9a034c2bb90130a5e3c442b6916708aa1464323407b86fe282c008872303b601ac0df8837030a133423f8735057a3d3421083d3021e01ec6978cfb08522fbc63381c7868a136a03dc7330e6a194c268895d133a26ac16180631b0e204c03d84eb180e287c38688b504b616fc0e3926702b1043e5058f4d084211fc399873509a2043c15f89ab1fb60b0a15fc5271e9a108432984d11bb234bc46382bf0a5e15b41ee8015088a27f215fc4d10afe0afc237410f88fe282c399873509a20a8c08786070c0a0b0c4368dd9180e032c83b410f88fe172c2dc83bb0a4e282c18d84d11c523ae44d589a91a5e239c91085ad1f96136c7bf810e857b20dc23f83d30636133426885fd0c36184450580111c5226ac4d48d2f11ce0af4211847d0a4e172c7e585ad021e074c97542bd8c32034c2bb90130a9e3c4462d8f4327a506161bf81bf030a0af421189cd08c60f4c069846f0bfa133400890d8857b20c450584630a4a076c1bf81bf106e11fc0c285fd099a1ccc39a83d3063613440088eb90b4238a44d48bf312b6018c60384fb1152240417e863505790bf6231865309a2251c4ea8bd103a6085442282ab015e325c66c42bd88c60f4c71489ab124a51b423786d90a4213cc7ae8a1f046e38a44d5892528da0bf4237418586fe133439181db00d606fc41b847f0e661cd41e988311416004424884f3143e0c0415e818508450af650f846301a611bc21982bd09110616505846308fe1ccc39a83d30ca613442d081850413318c237418588fe282c26d84f3143e118c399873507a6194c26887230a421b641048429086a10dc34882c307ea103c6ec8185213a26a45f9806309f6167c42280a50cc210922cfc525038e12042e5853e830b287c505847f0e661cd426883ad075e29044368997180e2f840c290d7038e1202104c4d107a611fc39a873308c6282c2d086ab0412167c7f545a192aa34bc4d690a30585167e50583af075a149423f87350ca613440c28c071e1221b20c2ca0b075e11fc2ea838f00c62a1c2cf899f0c12257c2dd818528e513ce23183d30ca613446c389ab135234bc5f98c6308de034c211858900c60bd41798c07092b2f4441e44919416118c23f84d10e46125406984230a4a20ec50f85b9074e12442ea9369086a301c17a82f310791256231846f0866124450f846308fe1b6c4b48ffb193e43ec32f842307062d9c24044918db6361c4d58d2f0d56081c7fd91e512d21a32244c6530d463fac44b89510742256c1bc84f30b7512060ac85be857b287c32984d10d463fac4a889551a5e0eb41d7895b135a428c86b82c3141a16ec2df8423116e12340bb870d04b6071c0ac84a319260af21f9c46321ae34c4631437f83b620dc6d99132864300543d08f3885c705b446c406b906e01aa12fc527074e206c4d488e702c612520b8c52709a2239c24a8fcb143e04bc1bf406b82e214640ed87232266097c319806a84bf023c3cf865b0d8646ac3f08caf05c501ae4189133141605c4047808d03b60f4c008863b00d60c842ed825f1e860c0a190c4cd03b605c441883d3141618ec035846f0ca611fc399873509be023c2688423058637644928d2f0642149c463838108c60f744ec87f908410f760e98e430d550e06300946c86431344266817109be20c4505847f0e6a) (ReplayFast.packedGroup 6 0x2e4036806f070a029414080d7009a03dc41b82f9212607fc3b185f91d1d07fe02683cb04ee092c10f90d08307029441b8a89070a0a0407b85ef03d60c3c100855715060fd44cc8a470c961bbc0afd047150903de41b85ef017201b4052838505f2335c18885b503d61bbc140820106922a245238a82817302941c282f90016335c189831101c201c40fe8280814b0e1415d82f901ee039405c847719ae0a6c05287bf0665029605c80df070a335c23b829b0bee0e7400587b102220aec07b80e505f20c6c11b878903e60d342ab88cd0822220c05280c301e606240af8095092502e61c282f908420d1426d90410172002c03880e1062502e61c28421068a136c82085f705f2060c18981ff072a02e20c1c06d070a10841a284db208217dc17c8183062207cc44280d7070a10841a284db208217dc2da84cd057603dc0728c3507a611bc1f5882b141608ac2d043eb884202e650f882b0171060e1c28421068a136c82085f7057603dc07282f907d6060c2a58c9d11090fae187838508420d1426d82bb01ee039461a904105f2353403680e50662423406b8277809a0f2c1274183870a10841a284db208217dc2a782bb01ee039417c81830666086c04283f10c8613720c1cdaf070902e61a284db070a0aec50583a70172118c0c182768173282c2378385057603dc072834509b630d41e980b909250aee2b58421068a136c8f2820121f619040708e8b001503de1c280f70576136c1a2842108ee037c66b85930536002c2fb86ac85770e1407b90410bee0be40ff80e101ad07fe1898557082e002a07bc82b01ed05d610d8d0c81ef0e1417c817508c6060c3f6827709b61f7c0ff80f684ef17941c282f924e6013413b839500160aec2ab8cdd1ef6104408285bb0666087c25742bb85f20c3c48e81350946021213bc38505f21fb4189857107d63fc20c1c38505f2060c07080df084201341a284db208217dc13b83951b56278418885b50ae23944045801884ef0e140c180df08420d1426d80e105f20aec188827703e601c42bb888485770e140c180df08420d1426d800b061e16a47f8413584360aec09a45a985f2152c2088885123e086c15dc333048a06ac15d83ce83070be49ae831305360e54005839d0bee3dac2a98557084210441a284db19ba247c082893502be030a0baca0b070a124c2ad82f9192e31c41d083a7143e0e543d88c1f22160c4c1888d4902ea29cc0c18c350b6a0042249ca0b06ea179424980e101be10841a284db106e12142d08a1f123a0e9c2468c01099a16d403c800a8b4303842f283950e8e0b742b8807109a6104492b85ba892717942a985571ef618d42dd43859b7606d212bc64b0efe2f5a030c19b00c1040e03584cd08de0dd421180bd202208ca039ca1f099a01ac38382570e0a1344039849302060e147c186388b3f1b6c914424981c2047c3648d89083a10540388085043a092224bc70b0e0e1e3424b4247848a091c373804c8ae340c48ee80848a331fac335866912f913ee03c871e89e7172c6da44df82a20edc7428158876f129c334871884270edc3c982130d2d12563338d4080f71fcc03d44918cb635fa244c58302e50b9e2c191fd04ea0b9a23dd403002a185c2dd410d895a043415e41558f0a055219fc6630f520cfa22bc71900f201c222ac195141a29b40a085a91432231a0b9d1fd02e5112e4fa8e0a884b19dc33f8651050e00920f1c1e308c503f607e8ba90add0f7630c900284d70054135871481df03c40778638828b142c3c18d5f0289061e325877d1d6d033e0a88887030e033c253808686a71ecc9e4432588a2115c89a8207064a15d219fc4ad0e310cde038832f82a216fa032c065130609942dd42bd84ca0a3625686130b75037674780dd137109d62c18e9484bf01e42dd4241874202020fcc77d1c91076e2ed905a80f730ac370841b06a62d3c3f586410aae375ca17406b8e46076c03588f504fe11fc03d84230bde20ac505880d1b6607e41208f930aee39dc2978f431e220c0c9e9808f08a909061e9869f099a17bc2318c2b08de319421989551fd626b41d3946521ae287c2fe830123a20e642dd85bf093e128c0ab847b02b21e9400a41f983b601ac47a827f08fe01ec2118db309b630ac1ff81f9030908ae2bb828c81b310d441e407b8e46076c03588f504fe11fc26684850e5601ec23180d9045620ac50583d30eea194c394831b09a2097c2c88a1f048209d4406425f8e46076c03588f504fe11fc266848500f608ac4158a0b0e520c6c12f85df101a09d416e8a1e84eb0f4c3ba865308c613446c389ab135226b4697858912b625c470482f505e611bc00584190a3613744a38bd113aa123400488490e1a244c45782570a1e3b0c10a425f8e4601ac13f847f099a1214395807b08c61494115882b14160f4c3ba865309a2180486b8eb9135626a41758d2f11ce09d45378a1f04be0bd417985cd092a24ea13ac4d10b8e17cc12f8fcb143e04bc8e8837a845701ac0ed8db311e9036603588f504fe11fc39180d90456196c36382e908321c8c811800b1bfe2032115c06b0456282c34f807b01b209fc23f87b504ea0af2165c84512210af628a84630a4a0af42e385df0c66180486b89ab1352249447385ad091a18a428342bd896e287a13ac4cd07a6194c035822b14161a7c03d80d90a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b61258a0b06fe05b440580ad1662194c5ef842914160b2660a91b6815b02b4125837f10160b24505416d86fe092c505809b015a05b45ce880b05930b24a21437f8496282c056850110160aeca2143258bbe203215dc65b0d922f22150c2f9105212ec19885f30ec6144c8e2849d0541092e125809b015a05b43bb80a50576287c6c383a7135626a44d688cb1a5e25c40358ced09b60c9416483d309ea352c1038429182a0bf2164c65b0d9246ac4b182c90d750c960358681091e0dfc1e9820106490dfe4ad847d143612340a243258cb61b24192807510310aee05287770fe226145f088130bd20aec1a39074857717f43f8898517c2417c1d0898d12aa1ddc7a68963271a0dfc975424b813602b40b68777049601ac50f8d87135a25c42b5846f08c61ddc50f8d87135634bc70483d3124a029421183a705762d5c2148fb71eb602241e0c5fd021d0aee364865b091e0cec5a7811f084213641e0424b813602b40b687770fe226145f085e90fe226145f0905f1b6612d20b6c4d5167e12143f8898517c251ec32d8daf0e2102b604d80a5015a05b40358a0b143e108c2cb8375074e471c4fd416d8fe2261c61690cd130a2f844c38c2d20e61ddc82f939d199e0a12056c09b014a1fdc2428b3f13ce2b945688af709aa2c843f88081080619344c38985256a30b44698be103d605b466a8d870e621bec3c780a1015a149c4ff93f110c102b62ad85fd0bbe29b42df8189032a4cdc1af836307060bac18b40a195ee279c24282bb25d215ec9f888d88137026c050806b099a282c242869f015a0bec1ca8a0b049643ec26d8ced12d62f8440a83a106df0c140c2424b9416160482f89ad12e233b49d784da828b184408740ad81421334242837514161a7c03580a50846165c4fd894512b22eac1288be111d6442a050c09b014a02b412589e316722b8c57a87f1130e26344c28be912e22f840a28b1f0142362c05280a1124206fc53782930e462ff44118fb502c21f24302855e828b02941258af515c61fc44c38c2d028a149c0ec911d0b8e0314537907b06db1c8c0f58ef082cf20346ff85f502cd028630885df014220342dd85bf23a20e641b6836f2682055c24f84a31b1a005424086610f4a0ffc213424b815a0d3c05282fb028a092c2cd8afd15d61fc46c58987131a2fa44ad897112aa06fc5378d8d13e62e7459891b90ca617bc975459b872a1ddc2cd8989155a43ec1a38a948b37166c3bb87f11b16261c4c6898517d225c45f08bc3037e342453786070c0a1c8c5fe87c902c2157a2cdc777072a02944c48aaf21f60cbe1a38a96849705141ca80a504962c9c57e8aeb0c9a149c976424b815a026c3bb832f04962624556834714863af454a424b85f602943f88987130a30b45f08ccf20be092c1d084d3860a24a2197c777014a2624557834706922a5c75e8a7c828b0bec1ca809b0c22177c16e85bb0b7e134c234876b01770a7418840ad81362cfc0528af7015a149c59991630fe2261c4c28be912b62f840df8a6f0e460a4c4118b2b28f64eac4a140ad814a2bdc59986110bbe16fc57282dd08d21c8c59087f108062e6a050c32f17f9026e05d80a5028a282c23184850d3e11bc266809b07a6226c2198469205a3faa04dc46f084614942668d8300d6134405090d70c0222544d58be101364a8c26d8925015a157c82482779ad61082050c06b072a0b742348765262a304c93c83a10142136a0a2c0bb028a140417d83951b222d320a2c0bb028a208c05287f1131a25545ac898517c225c44c38be9072a51eca3283a103360eb460f846904ee149c5e190d70c0a43ec56d8b0516062c1c54c8a0d1b1646e467d8ec310c6173477a44698b360b720a2c7f1017605144c28be11b2209da0dfcdff037e080c8a5414585f60e5416e8bfd02a2004c18840bb814a05143f88987131a30b44aa839505f611a495e8b590a024b543e2867919e602ea0b6cd6d15ed05161ba806b099a11bc50585eb08c6121421180bd199e1a7c0a285251f5e15ec4a68c2d11ba182c0b6885512da2942234c2fb072a02943f88987130a2fa45f084690b8e177c2bd80bf0bf206fc30cc0c5062517e657a8af7216a2bb2234c0a50bf218643158395101a0bec23483128c3301a46e6446988d224fc72845f98fe226145f0824b0bf2193437945f98fe226145f0824b072a20343918987185a0bec2fbc7c50cf1092e58f8b271642092c55a45ef8e462ff438381611ffa22d443045e5825e27c22d8cdcd0cce37344e4866507760ef408292310ae916ae33484a50e31137e26f81570f3516a66d6856c8b43361c26a899b158d166e0a88bfc83630ef40d8456b99da136a2a5cf7b222e1c7a29ac6111efa16ea299c2630aad13f60e6802489ef29fc53c907d151d039e073836489ab2cfc1d38ad0896b14041d3859a892729fc84b8a8e882f2cfc84b8b06880f19e433b81f1114a23b420385ad0a6a14cc4244263810e3b742df416784c6241c0b3801687e308440f843eb8fce16c21c2c1b9089e12d427e856c8683135427b42bb85762c145839085158d0aee3009097144e41bc85a8ad084ef09dc300933084ef2c145588b0704970eac82f422b964e0c9c59840b981be02e20ffc88500e1060e4e0848e826b0be40f9813481ef0e9c63840b9882e0d02052cdbb014a02e41a481828173) (q (ReplayFast.packedGroup 6 0x6fc53740c1813601f401183ab075a0e9c1d7811d014a1fc44c28be10182367c56180cf04ae1a742d0823707fd095e56686c927a9033e32e874f0ee61df438c871b159a4d047db86c11e5e0a3c70a40c18e9e0eac1d0810d018235a41808e551bfe29ba060c65d0e9e0e843b98149182501f601183ad074e0ebc08e809b014a01f42ad80cf084e2b145658ac313761fc42018987131a26145f4897112aa2f8412b84a301822b32213c3a1075601f421380a50fe2261c4c6898517d225c44aa8be104da11aa12bc40304ae128c43b881288d7156c1d583ad075e2ad455684030946184406488131dfa21dc3258bdc884f0294557826d86023954125cdff0299033e04d811d004601f41d583ad074e0ebc37b80a50efa1e0c408815510da222c48180cf04962b2c4e38ac3159a26ec3f88403130e30b447380c10a4e362c13640c18c22177c0a285bf1e8e2e3425380c08497029404d811d00460ebc1d383ab00fa1df43c18155019e2044213824b155a46b45704427956a46b458e424b8fe2261c4738be9185a240c44583ad075e21b41d383a10dee100c12583011caa109c2938bc3065609b688e93f1015210bc2d98edb1991092e5b78efc819f2b1455791ad15e501f61d583ad074e0ebc1d080a50fe2261c4c6898517d225c44aa8be118de033c125807d15962b1c4e3826d158501f64c28be1014a01f456d8aad21ae177c0a6c301072a24a441685b480fb26144c38c2d17d226344b8814d17c2255423d83011caa37fc2358b0121ae01f458e899b096e33b203ec7ab0f520dec03e446b97c2100c25188130bfa0324634826d10ee095c581426d88061494235414d97c23a4c0a68adb155a435c180826d1caa19a40b682bd02b2185c25ac62f002905365f0847b0602395425a8b011b1e435c436826d02da05342fe8838896b100c2518bfb02d9128e2938bc30656204c9f8860510da157c21787c888f72ad455889c306ee100c235cd8f27e221b421ec42f14a1092e0528ad915e22bb414293bd21ae092c57980c90f561ea41bdc6170029033e3f8898518de261c4738be9185a0e843b9877d0f0620440aa886d1116240c125846b029a033c5658ac7138e2b0c971843c829b19243318c69163a2c0c5708403199214949f8842e819f0e8437b826d019e2b7c56d80e7865610ec0738ee8819f149c1808e931b16053438c848d1f6e16cc06780a92239053637b8b73170a0dec097814d244616ca235cab515622ab44e18377087b100c88e93f11e3610bc251424b95da2b145578af30602198c1368c3101ca0cc2011c09b014a008c5f2865d0e9e1dcc38c871b26823cbc1258692861708041ff415f86163632011c02317c9055e38987cc8193177c331807d182205b203ec7ab0f5200540ab85c100f21c3c8e94023823a026c052847b00fa008c04bc34706920cf454e8a8305822ad2011c77d0fe226145f080231242184404b8f4d0692057a04bc98517c224840a284a700f2177c0da800b2062331a011c7850f06219c44e886d0ab603241a3834914da008c52182c11529008e29387f10806362c88e898713224fc40118c2d10ae10bc04b855f084a0f621b9c42f021d0cae2938ed6821f143c2af87ce81931e0c3c2887111e6217c0aa887d0ab61df41a38349067a011c556832b0fe2261c4c68a6d17d223f429384671e661d1203ec0a50136047423d877d0ee61fc44c28be100fa032458e8b010cc6425c1368acb144e17f40678fb7021d033e58e86f71e6a21cc11183728193026c08e80a508f601f43f8898517c21df40648e03208e2c0a064c07d0fe226145f0898d11fa261c5f48c2d0f0a1e0c3be87730fee0554438890b10be23cc06783470692011c25a840308d6119c3e1850d1cd633244de8a570c9e286406485d9212e10f225acae1152a0e6691a8c3503560b3a067c7f1130a2f841808349019e149c84b8adb223a0e5430c40cf8602177c136866319be2a1203ec0a50dee033c5ea87f1130a2f844c388d3185a140419e8ab11556270c03e40cf8fe226145f0877d0ee612d458e8b01156a198c84b8c110bbe115c1cc833b019e2a0a280c33d155912d63f8898517c21df43b984b515b62b8484b866318224ca40b644b5867a0ddc1ca82fb0626031488e44a39432332223dc33d155e11ec1a38349093b2a5c1608a7c88fb0d2453e447b8efa2bcc331877315da1fc44c28be1212e177c23d845700da0d1c1a48a97117e29f222bcb7308ad11ee0378757117909b6608830102da185c309801504da0eec62944278c2205b21bfca1902a9033e0e180ce82db177c0878079094e4744038848102a2221a08ec09b014a0474568816d0e9e367c32e87f1130a2f846c387730e361c649a08f2f04970a3c6ff8f3104020c2c6c683fe82db047426a8ad115ca029457b809b0fe22c844c3898508062f846c387730e220d1c1a48aa315120b0445f92e9082e1d5403c819d0c921c6208ec09b0e220c041a3834915462a241ca88bf0be6331a086c65d0e9e04342ef832508f601e48e840ad823a1e5204dc0a5013602b42668b3915c62ccc5678af520de1fc44c28be1102a51ec0b686f318f232820b6c4cd0fe226145f0898711a630b44f18b1f00fa1bcc6508b050dd61bba03ec40318423e042928e0327e2321c03e8a0d10da10bc45d8ef119923f1c3f28f571431) (ReplayFast.packedGroup 6 0x26d45834023872a0bec00580a50046282c242869f06ea17ac04d83a10b02442c91a90988137118c2118525099a134434e839508b6417c0cf8c01135626a426d8925118e256c36a809b175624dc21081d5091e03ac8408ea50ac9008e1ca82fb14760e5417d800b01824a7c005802301821fc44c28be120be3282067c90d06e503061ca86d5126e47a404dc6d505f60c4c02483112286004c14e80d10f6e110c20581a480fb1a0c4c48aae8047008c023c3471545008e36a89370e21002e0238023090a282c1e9877d0182287c6c389a911a626ac6ec83a70016029404d8d9f07fe01f4231865d0e9e108c12b82010a4e3cbc1fa93410e3209c40678f310b8e14fa067c74f0cba1c7c1288a1f07060e6c1ad917d0d022e8c0df40c18136002c053c65d0e9e024e17d839514de216427f407d890a0f4c3be846f0e9e108c268852512f610cc08683251b3e287c1c18d831b0a0ffc1d38d870c1608dc6e189ab135211e44928d2f11a6423c32a85650d520d6c50282ab1aad011e04d800b014a008c0238b6f1b3e1b2426d865d0e9e01f49a080931e6218ec0534093a8061c643d4801507360ce48be8291091d01f679792cb02be37fc79840478136002c0118a0b014a011c2c083a7235a287a023c42308de118c292865d0e9e121450580471b3e1b2426d82d900fa425c0448c71135626b44d880e51bb225c442b80931a1e150c2e380c51e620e0c1ec81130c8a1082049c4db05b21d3c1fa845d1ac61f341a2877308423fd415086e480fb177c19f8325117a0e741cd807922fa09ac30b83390b82123c88880931961011e3a7810d212e26ac6ec80ce801702940118a0b0136011c011837500fa0f4c325848514161df400580a50846165c237809b018220544d58dc11a5e44045dd88db0e4607ac10382570a4e231c34080c99a164dda060c2fb072a030416e8a6f02ce37fc31d82671cf213fc3349435251d03063be872312964402053c663101a18cc1b887ec80fb01f4005802306ea02942118597090a026c0609047014e287c5058663014a108c34080c9117a06d42c183dd01e61eac0b940f38cc616ac60b40c98a4e171c6ff853f0dd22454328864f17c2237c40a8c211f0224843b986391306050462b40c18136002c0528b7327960e7482386e50cc62e34818844f03721c3c73180c0814f177c0a2861104ae2d2c2df84a7029e2dca03ecb6f0135014e1dd85910f52114444c87528017008c0528a0b0136002c023c3a10b020e9c1368a1e80170294011842308de118c29283750b2e121450584d10fee002c1e9877d09da4ef489689510e761ce45f48d0f05c6150a005c0a50046108c23784630a4a0dd42cb84851416026c0238d830016287c231842301ee149484b89ab1bb2150c05380c51a1e171c1ba832b1b820224215807d101a0e0c82390971352234c50f84d10d02123c68d80f100a501f6391880912663bc2005c0230136282c2ef80a508de108c2cb837508c6011c50f866300fa0e0c404800b073a0e6c19f807909f6115ca0182510ee600546c3861713521704469812f06bd01f62ef80a508de1214211859706ea118c02383250b6a1c8c03e90470dc901f682382370a4a360c340848f1f5201f44a28ef103d6030626181b480fb193c3288a1f17c223247018f8110e203bc456821722a1011e29282fb072a00a484b89ab1b82376468785430b8e0314406836d062d00a61ca82fb0bbe03242da86170c2605442c240238052026c03e80a500462bf40238347155203042938c87018a479498540c18e9e095a023c09b00fa19743a7802307ea3cbc34980c1061500a603e80a500462bf459f8aeb0fe22614637898d11fa261c5f4809b161a08ac598946d21ee10cc0cc81e7005218542308467014e045428580f310b60d1c02340f3910621b41d480f28053079c1d080a500462bf45868aeb167e1fc44c28c6f013601f41158b3121ee039432e874f131a25544f983f507ee3cbc34983ff047e0cd44dd8ac1005204320f3c023161a029457e8b3f15d61fc44c38be9131a23f404d807d04562cc42198f9f130a31bc87b946d0332288c32e874f1322215c4aa89f3051e0fd49a086151b264fc423084670e32029c08a85c70a161dcc798855f18c62f441c1865707b221140f3428f8046026c03e822b0cba1d3c797830b0d2508ae052822b1b3e1b24a21422b814a288c3a78afd0182364c2e38a6e81831d3c1fa8491288501f6011807d15ae029405f8b2715fa2cfc57587f1131a255447e8987185a26144f9809b01822cc4115864b023a2c341648c41085a0a3c391825685931fc44c38c2d131a23f44aa811d161a1c8c325898513e61ef42168257051f149c9f88225085d095e2ef814500f222f208ec64b277a10cc3de40c18136008c060407d814a008c05f8afd167e026c03e8b6f164e2cfc57587f1131a25544f98b310456192c46d87230e761ce4679811d10c207ac0e48a1d2296447208ed3f10a4e0b7203ecaeb014a2bf459387f1131a23f44c38c2d261601f45b78b310c961ef421482c880fb029405f8b2715fa2bac3f8898d11fa2c3403e80c1a08e4c2a03ecb31045610cc3e191608047026c0528023074e01f4060811d1b3e26ec12b869d07fe0b0448b41bf85f208043f1411d813601f432e874f004637341d580a5155e1fc44c38be9019f))) (q (q (ReplayFast.packedGroup 6 0x177c37a86630d3a1dcc22d80c10fe2261c4c68985185a25c46378349067a10ec087816102a5043e436890d085e043c20284e5022e19fa0a9cb7308ae01bc45e41178cee194405040c1814a0d1c1a4833d152e29f41f68aae815f0cf48238aba8147108c231852504ed026e2628156812712fc24d40298052029404d842308c614941ba848509a20d3c01180a3018218044d589ad124a34bc4b8809307a630f45e8818703a60c7442380af1861033e5108a0d0166240c0f24093872a0bec242800b0cc6024c391880719da136c66386d502d6060a014c00b0046026c2318773090a1df41e980290cc630446ff8117135a25c44d488e7135624946ec8601014a108c292837509a20d3c22d82fb072a16d40b080cf215a331c210414d8676123a067c7850f060554436888b019e10142e48f410152151208bc0a5212e0e840a6858081eb146c079c07909b9039e0e982148137026c01180a5192a030605182fb102a0e841d58e55049635a205dc9210fe2425c3008987130a0eac5f488e718de039a04dc09b0efa008c05182fb017629bc0498dff0cc639545048b02817702945b98c95072a0bec1a4831301b6124c1d089288137008c04d80c10145026e05292e916422bdc04d802281470e5417d85df05ba16d43ab815102da1f6c72d86130029026e58387f1130a31bc2788be1130e239c5f48c2d072a1bdc701809b16561e4c3258a0d10e2240c05187230175028e583834f14de0b742e38601082e028c12983648177279c681867703d61f746788aba81371bdc34e8029015a0eb420b4023814a002c011809b0176282c50f85eb06ea1a7c2118485099a01ac22d83a71b0e30040cf89ab135226b46e0895b12e2335407a8678817703cc05d410da3fa2da2079c10d022e2b3c83787f1130a2f8451380f328f5045e64a811681eb2eac3e391b909c2072c07a41178eee361c2f4905f07420c1448b410d95a20434a3f411595123af4551410d992a208c5688a2701e717f45b4409b8046002c22d80a50136282c4f98b3915fa2cfc5938a2315ae1c9432687f1148e43544c3898d130a0bcc616895b12e24b2466a83fd06c2227c48680a10a1e1de408b40a192a6374416b81f08137008c052809b257a208c05084d100d61334242842306ea0f4c50f83a71b0e067c0a989ab135a34bc2c4817d09ea0bb417982f50dd9028641180a101e6045458f40f3904603cca3f8ace81e7208c0508725192a51ec1ea81f927190286a3f8ad08137008c005845b014a1a7404d84d1099a1214211869f06ea17ac2318a1f0a4a0e9c6c38c01033e26ac26d8925118e1a0417982f5186a3a946f2409b8046002c086809b0fe226145f080a1163e4e7482f40a18e4a057a04dc10d013602942f880230fee2ccc59084d50e621cbc5998b210c9a2b444f385250fe2020481f89850c16182417982f517c2361c07980a082270ff45f5410d8046002c0528113021a057e37986ef068e0fb4550410d821a04569ce8c9520bd04363bb8347069204545498a991f7a26fc54b83a70219045664a85e91b0e0fb453c4113804602944f38b3315ee2c8458392e915a21354086c64d0fe2020481f8987130a182c30482f305ea30b45f086771b0e03ce1fe878f17d5008e0118ce9141502eea218349067a2a3c75e8ac08047002c011857f05f60e54079882301761c8c0358a6f05ba059c319811313124c9a05dc00b004603cc41187b5257a02ec2ad834f08b6043426683d303a2045482f8feb02a626ac4d489ad087234bc4ad897111e213d438391b9116e3ff208ac0a5074203dc2c0410da57a156c22d80a5021a2bd458f8b290fe2261c4c68c2d12e2255433b87c71886391420282830a1e23cc488410d814a045458e8989021a2ad208ac39505f6045482f89ab1b8217da08ac39505f602941d0910b01ee094477e894312ba37043e28bb881e70e5417d831101e60f341ca82fb00260a740458071220e146c26c81451cda005c36a820481770e5417d800b004615fc24280bb0e4629bc16e80f30c66059c41189891576044e6e6856d07de19b2086c0f707420eec1de8bc51fd647f400a848d0852145428340f785f6134a079ca6f0c662da205dc0bb16422ccc32689f70909026e3ae8b0680fb218446c86010551008e052802300fa01ac2668a0b090a108c34f837508c60f4c04d8a6f05ba171c300890521ad026e04d9107017607ac5dc894517c2519486b83c081770e549d9409b872a0bec05d407d80464af4052807d14de0b742e38dff04e609e404d8b3915fa2cfc5938a23161a2e7459887f11d061c941a38a4717be43544c68985039a10dc0be8c6f07e1026e411839505f6026c1a3831103fa2a62060cb0701372f8c3f8407d872a0bec51d802300160294391839505f6116c060807d1602026c581407d90461c8c03e87f1131a25c41ea87c880fb208c03e87f1130e26344c28be912e22f843e387c906a240ec81c82d3063d01f695e839515e201f4197939b19e226ac6e087e881831c8c1ca82fb16422cac04dc7c514e9008e1ca82fb014a008c53782dd0b8e37fc13c809b099a282c24284230d3e0dd42f58463216a18044d488e712b6058c5d5825102e1026e052809b16722bf459f8b27161a291c3f881eb130e41ec5f487d281370e5417d80c1253e026c4da8cb281830e5417d93ea8137) (ReplayFast.packedGroup 6 0x2cdc978836b16a6342482f82ad09d648cc0cd8c7683cb07a429c41d385be18da0e7c6cf2166475c24a86651f6e24f20dfc4a70e4106e66378be10a5a180486b8c190106368c056406198de2f8429681b900c2425a0dccbe1033228c486b41a58f2e198c29086cd039d067e0b78679098e0a1c50a419998de2f84296909721ae020c83082b50159065e005847f012a172c4a78fe508de2d1c2314187801611fc78e867c8307174c16d417399f6251c84e82b1144105c63058081032e381a0b6c5cb04e6055a0b3c1511cae137a0b1c6110afe148432392070b7d055e0ab87f082bf2664880828909f905763cb86cf0e2e12541734157800a261a0a9c5bb094e12020a2c1410c7104e61ba8423017a4f9208bc2c5045e342a08ac6d51c7503de5658ac519922b0a07ac871149e419a079c5271cb1036e99c870681ab1ce4202897f0655032603590830999030630f86211922488205dcf7707a502a610080d50191002e415800a8143243428780a0814f1e5c863409b8a4e2fa404d40a5843e0cca04dc8e70a8202a47e540999812274a045c5811029002e41b800a80b7066449c405787fa20d44228a390b9a17fc7e54023a34e1b92009caf50c9a2bc2005c00b0046004c0458a0b090a015ca45809907a61334035877d00b6136c676896d12d6256c5f08943102a361c12883a12216287a04cc57f0d8e0262045c08b0026015c005802305f23634140882913be1d8c20c8d628117015c011805b001501de3088f4c80db0c0476383bb0ff1004e011800b00ae004c04580770136282c2428a1f07a60e9c3be8815135a26c44b888570e9e016c26d834505b210843e688290a1201b42f984190b6a3cbc6b184dd07060c3c25283d9238a06cc091409b8016008c02b8013011601dc32e874f00b60a04414806d0be6146c20c8d6309ba41a425291c5066a1eb451b408b8116282c242806b0d3e287c6c389ad12e2016c2b5408b80b6510c1a38c9520e9016e370913c8027008c05380570046022c505848508c636441e9806b06020e5402d831109b6004c67e84688117015c0118301072a016c18983110502036c00981fb011600e400c8468812740e438940778e9e0ba420789d080b70e5487d40578046002c0da803f0dc900a628d841901e5008e005845b014a008c014855b0afe01dc2688a0b090a108c1ba805b063602ec1e9877d0c9603dc0608527143e361c4d589ad1b8234bc4638971187a081c02b8d0b030a026a02dc07706ea02942118485141600a4011800b036a1b94049858716e60f4c12b805b0efa192c29386811d4e17a204dc2f50a4e1df46c389ab1a5e30f462189ad12e226a44738dc114ba026a03bc077001600a42bf8023014a025c1a38349067a045c07b80f528860b0454740f5893a149c05d80f50c96156c22d877d018204e46c389ab135226b46e08d2f118e239c4b88c69022904e654982c114f103d607a8a84822f0cf41a380230052025c03b800b0ab6116c0528ac1036a1b9455789c30126161c5b98ab704ae1df4325852700b617a455589ab135226b46e08d2f118e239c4b88115988630f417a8a5d00ae026e087809b0c0e04fc7e5410f8c0a13a42d6409b85ea0bcc6ab820f05a60f8c04d813907d5016e17d839514de016c188410d8c2215b207bc611028a15bc2538f47020902ee05d80f70f5647f207bc0bb10f22f6207ac2c1153d02ee33180ba818303dc1de83bb0d4d02ee2248f39021901de0148711068e0d2408a40298046002c052802914162bf45938a230fe2261ca218349067a2a3c560859907da012445f8b310be6146c3aa864b033a0fd426e8483094a128422c405b83fa37fa014c0230016116c052802900b61344242842306ea118c50f85250176361c4d589a9135a34bc4b880770182136c16c87cd098a411c1e9864b17a23dfc4ea88e90a1e0bd416540c1863612146c389ad12e226ac6978dc113520dd4268845b046e02441e9864b187a2f4402b89d511d20bcc17a883d1092227c48688af03e208545dc82d31ebd024633186d5044605747c6407786ea029434081b50dca231c0498599009219243258b7307a61b54048871b0e3e32dc2438dbd00ed0246048824d049e07f470a40bb80b6118c1ba84850052008c00587730efa1e0c3c283d3017626ac8238663119602942118525143e1a0424781b50dca024c46380490daa466c328864f012203bc126820722a102ee01184850efa0f4c3318773143e0e9c00590970bbe054c1ce8093129e20b4057c18509b5024e0da8d4f0dc9016e014800b01260984052805b158e361c4d58c27103d016e64a845b050a361c7018813102a2b444e38609075a21b43f8890d130e26345f48971087a016c28783d50f99024e011800b01260bdc58e86630ee62c741a38a9d129e2f52049c0290046002c05791df0fe226145f080a51e4e1fc44c68971130e30b44c285250dea1bdc22d8e031a46180430485df01261df43c2815511420d1c1a4833d021e2a7c5428ab702c24fc445f8b7307ea03d2049c52515a22cac37887930c962834474890305ea288442083fd1182024c19340af8ee600a4011800b0cc602bc1a3833d1532253c55840af992a380c34e80230dee002c22d80a5015e180484b8a271b461354562878302aa240c05d40af9c0602940058023015e055445087850f06)) (q (ReplayFast.packedGroup 6 0x4442d1805b02bf0be429d928480b71fc44c38be902be016c23d846082bf1fc44c38be9013226145f088d317e630b45668b31163a2b845798b03271a0e1c6c38a3f0bae14943dc93751c063b343788675055e42ba02dc7f1130a31bc4c6895511fa057c5868b2715d6288c57e843321ee192c6618bcd0566016a0afc7f1130e26145f0898d12aa23f4673815f15e22c0456f87b908fd057e67388d317e630b4325904d18b206741d38387144e11c423f8aed14da018c201819502be0d7223fce03129111c65f990bb17d2026456c8adb07834dd417ece031009067656292e31586100c0ce4097848e0be475e80970db64a1487d820123ca34dc17e865f0da60aac1648181043e247c70b80710b3e4bbc50784710c79025e75e91b7048e1f0404b83b58fe2261c6168c6906920f0204bcebd103a156c11b87f1130e26344c28c2d17d22fcc469895517c20ed452180f70692025c6738a79093a192c20185d7144e0e9c1c3806317ba057c43b819506b90ed620b857f0dde4e8c086424785f211948db881d0606091c3f8898517c20d2427b424786060be423282370bb6086c52187f1130a2f844c688fd0f820d246738a7914fe0ed44bb421b85f211942c586cb1d0e086c0f980d705c2091a181c2f908ca15dc2978e8703fe0c4413582e1048e086c10f8302849f0d1c127447b8fe2261c4c28be918de02640ab8af315da0c8c56c437b8c260dea23cc08102da1804576446b98d22f6c0cf41798b8a16ec0bc8d2488d31b64712444d8a2e1e643f042d7812a14b41119235186a0f1c07292090aca10a436088731fae0b5c0f5927c820b088c61a86eb0fea013409a810485a711343fd429f97e63e22124c11f1b121a3c16984d9082a0134038903104920a7c18941ada062053c06184b30b8244d45d381ad23e50d869658bf506c2155a053c6c308a229dc70a80a681ef007c6168bf30ffa37e41c38acb0c9a03da233c0bf14250e165a585770a9e090c2f6838487df457457841f98ba2173c43081f907dd113e5618ac5213e2b2a190c7970cc615dc2e18e870a5e395c190844f2762090a230cafd017e214c586419995b22bf40cc8aec88b317f43eb414b876e052c9e2814e88af0c146858229186603449c840658f2e1b3c331806488931b542248f9c88a3196c9a842618a42166401f80490c7a122c26c8260889b172c76041258a421b342cc80490442450c3078443089a034409240b9a30e02e4038444d8f4247fc00a44458b160be429086cd085a199c1148baf1fe61ac43238b75196104061118100828f1484366858b1d3a0be43318df3075208a42168085028e461c72b88430d7d10f69218bc087ff3af41ff8972868308048f28175059224c2192c57717ce041c2a78e8706820c9221dc58b0c362f9c0838f6f2026459c2d4443993ce055c57b443785f208043e58bc923ca43ec20082ab03023ab40388c9105c21e8c28b91968783055c53e42ff85fe30ca15bc7490cba0edc60b40298a421b6432e874900523d4409d8695081e01c40fd9029057a051c00a82b70781026604c89ce876714ec6d7422f8bb608bc25380791fb246220fcc2f5107900de01b846482e7132c5384113985a23a45f08c6f0de2192c4aa89d505ea020c4db83b302e6044c0fc442d8b161b2a213cc4d0ff9105e03b841702c6178472b44178afe14bc08689dd0f36111422093c5020907fe0fe81f3230e07fa205c09501d1096e3ba872712861e2c715825a87e3085c198813701f61eba1f7c5cf0ba2218451c941287d7186c2bb852f26a50d2e22691c4866f118c1a58420805317743a8802884bf1844132825f066d0f8e2fe837280bb28bc02e42e78d92161c93c82e683430d043234109834204221eec68b130d0f560f4828d002901ee2c5807a876b182c1da8816879b2d240bf40b182e202c21c5c38b214d0f2610d8e4e87831d243cd87e087531e8490a439f877a42fa1cec8ef10250e6e0a08bea872b160c7488ba913b90dce5f9895b0ff61c142e3892e836318bc00a8617038203ec0d841bb8a4206ea1b6c5c70077184414685bb013e129c2ba810700760412160c28304e209b41608c6505410dae2ed81e90cba1d243cd83b70c390d966038d1910c10c061808dcd1a42197c369897512810d862f3807086af0054226828a86a319a4258434583d2059c14684b4867f06542d6400b80161b420d4c00b03510cd6005943c8417002c105432b80161b12192c00b0d090c7e0059474863b002c8a7430f8016468a185c00b0a210466005811885ef002c45542ed801631fa174c00b0b710b8e005896685bf002c9cf42dd80160f2216dc00b17410b5e0058850831b002c0c642d380164db2165c00b23410836005820c8593002c1ab42c180164c3a0b2c00b02c90ad600585788563002c6a142ad80164c4a155c00b26110aa600589ee81d3002c07442a180162cda14ec00b157d0a46005847e851f002c546428980162bea142c00b16790a0e0058b2e84ef002c5a2427180162ba2136c00b161509ae005839e84c3002c3b7425780161dc2129c00b1649093e0058aa6849b002c56a424b9c52478c4d48ffd1c5908fe3a188b0845f176c2dd422b895a171210bc3bf2181083e3a187fd050e19e20fcc7e705ea020c510884d141a3934484884109360f920f3c61b1b9d066e0058b250f82) (ReplayFast.packedGroup 6 0x30a42e3809f839e027c08641e98a3e191a0c0c2fb0432059c1328087810e0f5403c8c7482bf02dc01a815f2616007c0c041cf8c2216ea0c0c125257a1b9c02485990a42122c1fa822108521fc44c38c2d0cee2c749668bde82bf1b9c024863d1a9e01c4092825f02ce01840dd40b7806a0bec232823700ee168c3f88987185a02dc07980c108cd03ce3678e7d186a01a419440d583d21e840e740c1803e003c3f8898717e630a40b7898d12aa30b495e92d508d6060c681820f199204b40128ae315c207347cc40b78432059c15e81b080b3059c02c408183e60c1a02cc26f110e19ac87e874b09f500de01a8167183e0e841de8081002a17f4115403580b200d414081b505f202dc01b820123ca43ec1648181070609ac14b83c918c21bbc49880c12772300a060d1e521f6060488182ab04020b2436d859f086e107a01bc0b7006a36c406080d518061cdc01b40d5816e030401a8db1036a0be43f8898717e64c4480f86ef0b8e36bc4f685191fb20aac8c440b7806a00e61a4828e806f01640798094806b02dc123804701aa016401b946b012a093c19785cb05f22fdc3ac815f07061c9c10181fb0fb200e401a8df8848f01643e080b701aa00dca358eeb23960254127832f0222084637a815681ab035405bc03700b20254100868f047202dc02d828923ca0b24293885c816f00dc3478201016e4be40afc059012a172c5fb87f10706261c18c8be9197102de0af80370d1e044402c809505f243ec1c1800f17ee10e439385cb016d057e01b868f040208e402c809502be1b6c633805b17662d3c39184c307ea0e0c97c85cb08e9056e48c899c806f016404a8037049e03040ad832f0b9632f480f415b806e0356a3580a188ee335c1879446806f0444050805b006e030406a80df08ca163c0ad800da422154c2aa9031001a49c20adc0a100b6007c06f858f2422154c2aa92710b8e0fd41c18803133a370419e93c6806f028402d8059012a0304388883f0e6e00dc079ccbd05a50286088805905f2119475e80a101821fc44c3898d130a30b447e895518de03541298289050a09c4136811d05ae0a0a06ac7f1130e2fcc02c80950872091c22740c190620162050c2f908ca016404a8ebd01e60304088845b104201244188599058e0a74154824d04a60a240b2828504da0a0c32580d5130e26344c28c2d17d2239c4b8895518de1bc45e6815b064e2ee40be83fd04220894050415b8c9640fc17a809501aa0ab439d815b0cea00549f8851507ea015c241842905650a7602c883105f2119408880950fe210e44c38bf3203e0b4c2e58b7e848f455c1f741999b26009c0ab415d801e209c681414b8706003a089c2f90225046612783471401016602c80e881f70d2408c40f788ee335c187925a80c31774309849f0b81016602c80fb28d6018471b811f1b1240c41f387d101f1018607d805913764c2c0a5946b036a016c367815d024a0d2403087f10102261c2fe806501ed0576232858f01be511c81892110aaa171c93883e7070642ac4f2414ba8d606d409286cf00b6160c13a815d048e40c471b80f71352280c2fe80fc824b1b3c6a781251cae0982093c0d1229a049a07dc05905f2052c0c5828100d20664361845120fe03ec027829d097611cc19481c1037a048c3b4807101a2104c6bc429d8d8641fc17c879f25de4b841a5833081f71b0c83f80690a4216641d4859d038203ec0688126833301640a5818b0502067412780690222510c17c8199009e01843f8898701ee1e5c0bc81af89760b3c0e080fb037a0ccc0918e5704520edc06841798c2612b40bc419980d20be436685210b321db41d488e10976070407d81af0742049c32380d10b8e110c35c8e750ee60c7463e418b85f21b3c0808223246a30d49778ff903564664034916c82970be402c86230502044e76382c525de37f407f8bf908ad018602c869d0f82113c3f88987130a2fa45f98099071600145768ad915e206640308a3f06c9016602c946b036a26ec985805b02960a7408986db18be080411c8ffb169e4d445d986f303160c64942872302ee0e0c16582eb0a3a098c079860126d22c0a089c33d0fe22aac55b89c315622ad41bb8aaf130e26344c2864b02250a7602d930b036a51ac232868f01be163c8189447242215542e3927107ea0e0c00689c50de6263c713414b80b606d4a35858302961b6c10082391ff64d440c5831917661c8c1c182cb0386116428e414ba8d606d402d82470b060d243e0833d0fe22aac4e18aaf130e26145f9800517c2301403382270c22361c2e387230ee60a342df814b222215ba123c58308ca15f4838903107ce0d0a02dc33d0539016602d82812886025c8e5819d049e0a0412382b9289204443e086f50fe226344c288fd17c2428c1a38ce7152e11fc0ab8a950db214842cc8e0f00524d4495780710bfa0162123d4490dea1fc44c3898517c22fcc5f490a3068e380c6738a93152e2a74506806726ea08fa0cec0df19ae11dc14d9210812f0b143fc405b85f20c6c11b805b050609dc1a4828f08ca168c75e815f05120b7c138826d063e094c3f88f0902e2345c325898d00072554001405b848e025c02d881d236e1fc44c3898d130a25545f0819d18be08043778eed26ed06761a48be901322fcc53c8a7f150629f451f83c080b7025c12382370f82)))) (q (q (q (ReplayFast.packedGroup 6 0xdc021875915f9010e0218037008e055c03682bb0eb20cba036c157006e011c03687590c020cbc0218093848248d2036c157006e05b40368b0115da172c6ba404781261c8c0218047023e51aa023c09302be011a05bc03505f61194a3540938e46010c0098035054e01a4079809326de50fc05b9062812700d402180f300d2011c393872305f6024c71b9063194202de85e8e651ca60052049c035008603cc01b8069008e1cdc0ab806d00260ab45c38b011cca1fc430083dc808f055c009803505f605b4232804681070bec33187a713ae1b7201bc03505f611940c780368087020c049832f02ae02dc3ac401985f605fc1df833123021ebc62a8137238a18bc02181770031024e0c78083006e51aa041c0b7006a0bec23281190362024c0414119812600d417d80830232067c0bf4119812600d417d8465016e004c3ac820c812700d417d80b70295020e04a8119006a0bec23280b700da004c16e820d0dea1fc40078987131a30b45f4897111fa255481b80830ece1f5408e8e45071a0f5c04987ce81071fc44c38bf3172e02dc0078be9206e26146378be10a4a1ee40418f8104f5046601a82fb016e01b40098b3f13ce2cac58387f1001e261c4c6898507060e341c7895517c24ebc7018805164102de08c946b0266046405b803502ae0f34a21816d00da472c858944882db004c08884388267063c05b4119816e1c8c0368013006a0bec3478201007e418c11c83150d3203141fa841326821fc40688987131a3ac45f4895516b24bdc2a140b78e46004c01a82fb055a02dc08c81331a260efc19891810f5e275c8348669238904ce05b946a806f00d40608036823302dc0098119287d02de009803505f611945c380b7026602540af806d022205b2099c0b700260cf40c640b7802600d417d8465170e0ab405b8133033f0efc1f8413380262e1c036811105ba50fc30082110e6e354458e40b780da004c01a809505ba1fc44c38be9016e171c2ee82651a0e43f451240b7a7ea0f52036c03505f601b46c68035002601b4099946b016e00d403682fb0297052c9d740b7816e01b41498034816f00d4009806d026651ac01a801300da1c8c20580b702220bec10093af007e418c11c8315070610e434c872708264d040688eb111ca2bd2099c1ed07fd01b60cf806d02ae04cc0d8ccbf0b9621ba0cfc13302ae01b400981110872057e39b8bd480db01b401a41578026102a099c03505f6037c23289b90722335ca35412d8bc6179c1b340dd914e033205fceb101a1004e4188012816f160c06f907101ba10746ce4013806a0bec00980b7076651aa05bc20104724a1204cc7490cba40d409d904480fb14ec7079062802701f4009824e80b30b1425785b0802701f4009946a80ab176ca23401380aa01f43e08013006e044402c80b7065d01660d88037806a0bec06f858f08ee335c4d98a7305360e0c87e91870ab23dec26c823b0265004e03e8055006a01dc02c87f1130e30b45f48013017e2bf451184670a7e171c1a240138fe2261c5f48099130a31bc5f08bf3185a00d401b85c7068a007c3fe8013033e0e0c6378be1025a262c0f58287063203144de8adb15c61ee40418a64806f1fc44c38bf3006e00d202ac07d28d6015403e87c1022200d407e80c103da057c08881b104e6055c3f88bf708f22bc45798987131a26141c683af071e25545f0880483db0bec6858ec701fe0e7c17f41b18b960cba060c47719ae0a6c1c980b880ab01f402a946a810f0bec0434055806a030403e807701fa1fc44c3898d130a30b45f48bf312aa31bc63481f7164e2aa457e8a23161a2cc403180550c96260402f8869179a242445d81ed02ce06c4309822a83db1fc44c38c2d164e2604325898d12aa256c01a834f003e2ce45098d03251a410c0f6917283ef1fc44c38bf3006a07dc01bcbf718520e0c0b3862f006d07de3f88987185a31a44c28be1131a25545f98c27006a171c1a2801f257a003c0b780130ba60764107944905fa472a0ecd2bd163a2c7c1c68c590585066639181a5003d021e0b3808680b3037c01a82fb19ae26cc1c180590267007c00740fd8d9a01a41d480f3877a4602060c0df0b261e242aa85e70bc61034038839703ee0564417407d806a01f4060827701fa1fc44c28c6f00b60bec23282890a4e3af4079826d0c020ac207ec0c10b46016a060c07d0f82044401a82fb08ca04cc0af803505f611943e0811103321fc44c28be1018203f42e580b681fb1b3c01a82fb08ca2abc1d58c73212e17f407e8aec833300d417d84650f82044475e80f308f504ce099807c82bf27cc0ab8afc826700d417d8465024a168c3e080c182221fc44c38c2d18d2001497c40b78a4e066203ec03505f602dc154825304ee11940c0828905420b6c060827105c61fc44c3898d130a30b44aa8be119aa19dc398813305da4274141810d05be09b40ec93f100f904ce01a818100ee03cc16040c184ee168c092822105da10fc14140b7816e057c98580350302007c17d8465046e030400787f1130e26146168bf317c231bc7358c29021a004c099819f963e2b7c5808e03071a14948308a648267174c007816f084a04b44c5840307fa14f43398287155a04cc81f40139cd62bc4009819e821b1b3c30880fd8b0603f2060c03503020bec23282370182160c3f8898717e6) (ReplayFast.packedGroup 6 0x481c6a48ebb013e438400a40a58002148437380a50b8e0994174874d05c23442052c2f9051a16ec2df84a71a92027c0528014813f069c371862680770164000808708c60f4c3258a0b144e44c489789ab0e861d042ea89250b1221847ad82f505e6036201bc001000600c41e983750056287c0738a0b0ab6105c0268135006e00ec2e3826505d21d340fe82e10ee61e443c98245076e21dc10f891f03120f3a01dc4170c22073c01d85bf094e053c72b4037800201641e98375006200ac50f80e7082e282c898912f0e460db2015c0590002108c5058a1f070e192c3af85cb0a4e41e417a82f305d244bc4ce87910f26181c6ec802b0c71000e0008059010e00c42118a0b143e0e9c1c383d306ea192c01b84630a4a000c34086870c1a16244cb860b0c1223544d5806700c60d6c2f4823f055e2832001c00100b21494088823706ea192c18d85a308de10cc0c18f09013e182c00182f3065a03cc14f8950800700041ba864b1186000c80240f38002021c1ba864b177a31ac196409fa6ca289a01bc00100b200c42118a1f070e0f4c1ba864b1416156c75e8583091e1a043af8611006e084c079809f0b8e0ba46028791132e21dc46881951c15027e2c1809e81e7000402c848f143e0e1c501912f1352171c469844a806f148437382210092122c1f38cb7195216ea018c08700b2000450f80e70dee282c1d3838707a60dd43258031006e118c29686011a36425c898912f0c1a0bcc4d589a90e86171c49288d3043607e47b8846e806f000450f80e7001a0c0c0da40318002287c073800d14160f4c2ed803113f210b2018c001006e118c29b837508de00c42fe822e8063016404383a7070e289c8988031225d00de2ed8577006d003606f84650b1e0032073c00100b2282c03580112289030e00080c3084503860008423119e11ba061ccbb08dd02c60008059141613340089138810f0004268405980020a4201cce03146100d632f8468801f038432087691d11000601a800101620162005c08701250006000800b00710006000800b006a0bec061800f001646dc40e80e9000200d417d800b0502080420081b5250a317c75686ef0742313a061ce370501003e000800b006a0a040da820123ca43ec87f864107061074723800e816f0aec32d86c30f2e0b447a8846d0d7102d687e82fb183e0de40a8945a816300046b98034805f0bec6e68d210cbe1b4c0ac80c320521da42db883b0b3e00bc13140938aee3a1c4e5408780de16f202ec2010db61a2414c876901c20e5a00fcb4904624d642bb8e8712ca24c410189ca802f04b42ab4001801600e402e80350002007c00b805982fe0162041ca172025005e04a82fb0cc6020c3d386dd066a3a4c5be83c3002d01b633182fb03e60874448405d803e03a202dd0430e09007e005801f0501010e6d78b4b0cf619940ac8532803f010c00f800100161b3c007838302d606d2021c03505f62e34000403d87c638a201bc1630a69009e0b3808704ca0e441338e788003002c000828080272214365807104ce152a000c00b006a004c02d8013012a1bdc00085270b9600d41a787f117ee364c4c3838f071a009c5f48bf311ce41dc3fd84c900be212c484888d20960f7c02e4001800200da009c013257a007c00082370016016401e87f1001e261c4c68985184e30b45f9895b12aa2f846348c29006e05bc2e585d3071a017c484804303b219dc1fe8d030dde125c0e580248087288c5938d0309fa40fa01ec013003e0004005803505f60e7c9fa80150fe2003c4c3838317e630a401b85c70b9612bc2dd85bf095224fc0ac81f30631004e005801301f500de005847c8027004c3e0800100160ed2000c001001600d402d8001001600d48f482fb010236bc1df82170cd20cc409b803d0f5d000601b803505f601b495e8059008605740004059801606d2021c06d257a010c01b803505f61d1c02c87f102ba263487c8b2680db03a401a8219006e0bec8c3800f07060c4c07085711cae01c420884a51911016e0bf81b480032c8458e8b2700022c7a021c03700864af402d800b1b61016e01a82fb02b900de00580370e6e36c201bc00b006e20c46014037801603ec01b801f001600d410c8043236e06d440e831b069229fc30080b100b2290a021c00b006a010c0da4059a30e086a023c6070772205a021c2fb0102373409086690a320cc47ec80b4806f007c00580fb0027060401a400b806e016c01b824f006e002c01a82bb007e0a0c13887f1130a31bc00980191d7a09dc191826c8027010c01b800b05760a0c0098285007e09c43f8898d12e21e0411b831b012a011c13b826d02e2266a005c037001600dc1298013050a025413b804704da015416f8165130e26344c28c19185a256c4aa8be103363e047018871115a093c01a82fb046e020402c822301e64fd41ab878680b3010c18d803700260c2c14188db14ea072410a4043876600dc021800b849e00dc01a8013003209dc75e826d0c02024c0054043806e093c01b809504ee004c021828904a60c6c14282a9046e011c13682df02ca26344c2895517c21ee47018f8110e221b4456842f27e20b8c33883ed118a0c2c14180e711b5011e04a8037002600d417d80591d8e0a0c1d082f6808700dc127803505f6119201bc157008e00dc0d880b7006f011c0ab80350032)) (q (ReplayFast.packedGroup 6 0x234c073800100b2021c1c3866f0f821bdc32e8749188e11bc63187e5180a019c795835d02d205ca017c0590002021c5058a1f074e0e1c015846300060f4c3b980110cba1d2462f871b0e32311c26d825100f211bc1b0843307ea01542ed84211e7e23e447b88d3145a17941af402b8002000c50583d30026009c2668653005600bc052402b8002282c0018013004e004426683d300ba136c180808b2606123a009c001143e039c003c00318be522c3724003800201640438a0b07a60dd43258003069e004c231802b0a5a180401d84230b9602c437b804109b62d7425c8183017e001c4d589a9124a2fcc4738d2900c63f2c2d6823f00be28344848191093210d42b4400780b2021c00085cb08c6180429683d318e6380c84b855110e22904481899d132e162446f8fcb0b5a02cc24c800710e9010602c8087000200ec1ba801308c6282c01586010846172c05883d3171211bc2908003069e192c373804116ce435c1ce8383071a0e3c4d589a90e461d0442589250b12239c900888d1f9604bc0598c1f0286062405185a307a10106000805906ea004c2318a0b0056180401d84230b9602c437b852d00060d3c1e9864b0ee61e443c98041084220cc48d8867109a2234484809b030626a424c90971f821d0c04b404180b200040098463141600ac30083d306ea00ec21185cb171211bc37380b100060bec2d181bb044201246a78599091e160404681dd07ce395c7428c731aee113406889b103660b3418988571bbd00ee0008059010e004c2318a0b00561804001834f07a60dd4325803b099a01ac0088e2913522fcc85d80511176092a01dc0870002118c50586010a5a0d3c1ba864b0dee010426d84b90076435c1ac89ab135226bc2478d2f118e239c6318f7f17a21a8c4ea846f108e033c060813d01da0ebc21081b710d500ee000837508c6282c300852d0ee6016c01d85c7230e0e443a682671cf2317409783a10b5e43c484b405b85f6037ca2391870bda0e446eb8f0d04ce4bfc66b809e8083000423182fb1416086423291870076435c4d58d2f277a11bc2168081036900ee000805900b642ec231852d0f221e4c01d87fb0ffe0e3c020403b80b2021c2e885cf10c600ea02dc00108c618044ce8997124a2f84447842d064611ba01dc0010842118c296803a8083000402c80870842118c11f803b90662832015c00100b2004c2318003069e0f4c1ba864b141601042118027099a01ac008803b09b62d7425c8183005602c4305860900b62832015c059010e175406c8869117600ac125403b80020f4c5058375002601040018027099a01ac00884630846149432580c3084220cc784805b0076283202dc00100b2108c2928f0900d613341ba864b1206032c06c8c29133a267c6ec895f00b6343a06cc059010e174c2ea886281970164000806b099a0dd432590bb071a267c4cb81a912be2f8413e87051c5248cc0c3403b80b20a8c1d6837b0075030e00083d300060104013806b0026118c1ba842314160044896846f0dce148417d85a303760884024859903ba09842c0808b011a184c28183e719521f844d88d7709020b3442b81b303e624ac1ec40418002015421081c70002016404385370026118c00182fb07a60dd43258a0b004e176c266806b002201042c0808b18fa2f144d484bd17e642ec21340418002016410d846f277a4c444a84013800201042108013038d02fe7ed8791135626a469788e7021e1a8a04bc08700b20ebc2e58527148228344ce8997047e376446f80cb0a8a16b46d384088027000402c8087012e010400183d306ea192c50580bf0186123c2c08013099a01ac008909d18fa2f144d589a90ba2169c4638bf30ace0bc485d8a068027086400940c38aee3a1c0ff852f0e8e4fd487f81c5230e47f40f440bf846e02fc0da857f0a5e4fd435340bf8002016421185cb0a4e0dd4325846f017a030c0708f7309f21d0c3a08dd9039a26740318024802715dc8c38e870a9e395c03884cf1d62004a04bc0590002156c00183d306ea192c5058611004e025c266806b00220ebc1d6837312a226a42558e28808300040018a0b00821b94000858305f60f4c0f682c501fe0c144ef8117009e47f409585730742380418881c30852082c7f584cc814b160404b409f8e3a35641a8404180b2021c000811100060bec1e983750c96282c3e0823708ca3af4211848f0b02025c04f86070c0a02940208005099a26a484e40a58002016421183750c9611bc05e821310e2283445180a528b234a2052c08700b21d0c11f8063071e26743af8dc105de07c45dd404185f611942c185210dce08840248d4f091601042208e57196e02fc094409f810e016400084231d7a123c08887c118e600144d44097800201641e98611004e1334035801100774274018c3731351000e000800309b600c40c2403780b2516403340318002016400184db143e0dd450586e5012e118c0ce84230a460164043800108c614941e9864b1416060c25c8a1f01ce1bdc01882e9225e30143c8860b133a267c4cb884d0b121bc448482f5144218e424d83fd07c900c60008059010e0f4c3258a0b0306118c25c8b5d0baa218c01d802b8c1618245064003800606d4000805907a60dd401880030056108c50f80e7006e118c01d85fd014a02f4026843126fa0a342dd85bf094e) (ReplayFast.packedGroup 6 0x282c50f8681070e019c8a2899d132e231c468870306b5006e001801b0009005e00280030e92317c0d24013800201645058003000a1b0c32d800f084600442c080130a4e172c64788150ee64b843dd90e88027000c00286c30cb60e540da4011800636cc002c831000201640438013091e004400784230f82282c2c0801708c6077c63889a901d6001200bc0590002004c505848f001e108c00885cb0006009c64c87fb0bfa26745b48dd9002d009e02c80010006004c2c08a0b091e003c21180110b960dd434e87c10e46264c39686630f2e07d401380bd0c0a181c7b989151bb22f844ce8815180a1ffc0568a1f07060a8c0a48c1f1ab212240da4027800201642118c730d1626a2009c0590002003c0088013004e02f4211802b8b96056c3fd402780260044013802980b20004231800302021b3400784230b961fec4ce8dd9124a343c1fa852110621a443148a0a804f33fc001401380b2000400784230022172c1ba80030d3a1f044c9872d054e388c50584db033202f40148027002500a60008184804f000418280530225005e05e8f728027118c68781b91229004600881b5000200442108017038e025400186cf0202088c009804d052a099406a4017802206d40008011084202540e38001000630d491a8623020e08d42c840118002025400781110022118c00b80bd005e160401480270dc900a600080590b02123c211852514160dd4266806b0bd600ac2e985d5006a42ec4ce89971bb2231c5f0854305e200a443d80cc806b0004043848f08461494432886110fe00a44d589a91bb242040668542804f000402c848f012a118c50580030d3a1f0437b8027143e1a041c380350e461acc0339131228a06544cb8609015a2344157835a806b000c3cb86cf00ca074c1bd402f80020164043801108c6003c211801708de02f4292811106ea00bc266806b0bd6040c1198fa9030623742ea8b91015603344cf88812176212a017c00300d20be404a87971c46009c0bc804f035d005e02c8001012a282c00181250332005c372402b8002016404385eb099a108c2928375185231f464c899d0f1e1e3430581928053000450580390115007e00080590bd6287c340901b044d005e000805900061b3409286ff0b3201a407e88e10752287c0e08127228a110c2734011800601dc08686e4801f20c4000801100061b0c228809308c6007c296800f1416180400b848f03be26ac49280e32422108200fc01100061b0c22891871dca01c4007922f0cb6007c2ab841520fe06b200fc0030022006e01380a6802f000c6d980119062005c00881b4802f000400f80171416004400180290056118c017801b006a32c4072810b192e02343b984531a0100d6001822907420ef40448429248d00be00b8dcd0002005c00191ad00d613340148a0b003e00ac231802f05f619ec33282430c7600041ba855723120fd403789fb040a2e4418b899f07060caa017cc350a5648d2015c0290006007c00b82fb06420082014c00100b2007c00b82fb141600441ba80030d9a040421e85210b16051c02584630c1e122c2668601088a171c8c3854d2272210c6eb8d10803f005c0088003003e06d2010c38501061fb42f69116803f411c6b88b4b008619ec33285e30bce05644178070802f00040088421038e00040088421029a004e001862303150046008819d0dc90046000805900061b3c02a800d08ca511c03585eb05d640c42e3827503c5001e02c8387074a04fc1ae40039062000402c83d31416000c00b8013003e108c00384630c0200840008059010e149c3e08c5f09b600442378381086613b47848923124e0ebc1d686310009004602c808718be197437b86010b96149c33787c10db21484707813b013201c43b9816116ce435c1ce838d135229c447384bf0b59001e0008059002e007c21185cb00260d3c50583d3000e133403580110ca60e746948c7d09e6181c302899d133e0e842c083ab075a37644af830510ce1c1c21081d51126031c83b402180d600441ce401f8002005c0018a0b07a6007c26680110ca6034c23783f30006002c009401f8002004c001801714160f4c32e8749188e11bc00f84630c0210cc01087730139008600084630cba3c348c385fb0742022200fc013000601743a4801e802f000402c8a0b07a61f0401584630052005c2118525004e133403580110ca600c4017846f08663c246318cf91fd625444ab860b075a2fa45f988ff147a01fc03187fd071a0082018c00100b2021c329842305f60d3c505848f0b02022c63e93691352174c2ea82ef17e6256c3fe870707060e34128886107d23c82017c00100b2000c0158029002e009c266806b141600441e98653107601f4017803507420eec40a837b006100d687e8c1f02a224fc0f0402f8a421b643ad85dd083200d46b186911456120200bc00100b200a401584630006282c1e9802f007613340358653002e11bc631895112aa26b401e40178db2106c00780168077009c014402f8002000c0148a0b06d60042014c08700b200040158463000619bc50583d30f82287c1c383a7005e108c07386f718be136c01d87731b0e27148a289ab1352174c2ea8d2f17e6234c538858d1e5600a43f282088077000450f80e7056e000a017c0011416287c1d3802b08c6000c1e9802f1b0e26ac4d48d2f17e6))) (q (q (ReplayFast.packedGroup 6 0x399408283988027001c00080911416160400981b5000e0004048806d091e1b545058049003a265c5f08c730bfa16640a985dd04ca02d414a92132535007602c800700161fec2e381e48027001402c8001000e000c048848f0daa0dd40058663143e1a048ae8387228a265c3b988d106760d6c21082510092353c39081bf17061c6c8a1807901a249c412b400f800a0164043899d13563814352400b800a016400380010e461cdc08f837480131a74003c00700020164002801d07a6004c237800f084613340138775012a149c2e587fb109e26746ec8d2f1dea352a003c02b012a001c6b98008800f00140008059010e0f4c009846f003a003c21185cb0ff6267c4b8878107c2265c46885270016123c50f868100521a1c359800703ae19541cd402b800a0164000801d00120f4c505877d228a35cc50f401d80161b9400180590002002413f865d0e46004c007842304021a649a0801d012a172c38f82511ae200a600080590016123c50f8681070e0e8c46b8c04803b000c0008005010e0164004872304fe1974100869907ea1cf439f872707a6004c237800f0846002c2478a0b0b021df440a89ab135237646978bf311ce38ac031886110ca240450e887f003a172c4ec80dd0a890076001800100b2003c00980090e4609fc32e82010d324d0438c941b0a0a004c0079341001208042dd800500020f4c505877d0b8e135c87f82e880270004004800b003a004c26d803f0369009e001800500b200041e984cd0eea194c13f800f0846002c505858101ce022c63e8bc5143e26ac2e385cb091a073c01887e70b11007600e8001001614a200ec0590002002432e800f08461b846078b4f0e460fd4207801d0056025200ec00500b20004004865d07a6282c3be91450c3a287a009c0590006000400284cd04fe002c05d848e801f000400585290002002434784210002002c0a640098006021c0008059000a002c24783d306ea0ad439b864b012a003c1a780130846172c27989a50ff60bc417783fd080a26744cf899710920024697897112be05f446f88bb1212391431c801b09321dd48dc825a803701642e58527067e47da009c001000a016400782fb06ea1cdc005848f07a6004c26687751bf6136c23289c08027002c372800b001a06d2007c003000201640028087056a02541ba87370016123c1e98a1f0d0245741c383a30d6600744ce899f132e4d9c6e08d2f12e223445dc8e4506b6072c508400b801e00441e68059000a00040088095001611bc00783d3143e004c2119157133a267c6978971003613347048c4b08c602a426d401380b20014000800b08de003c1e9801b099a063c00984630682386c26d4013801e00445f386d31b5d004600180e88017001400080590016025400984230b9600443fd899f12e226746ec800f07a6006c2668c4b09b632e48f2401ba916003a009c00500b20004005800f05f20f4c3e584db05b2006c63080c912da2fcc0bf801280370004001805918c209fa005c0590002001400783d314161df400584230022451450f801b09b633b44b6896b17e62f8402c8087000a00041e9877d102a2e5c00786a114820744a4584cc8037000402c84230402479487d8549007e1b8483f90ff018a24fc1c1865d27ea30ec67b80608023003c00180590002522c13f400b8006001402c800107a6282c3be800f00f6076c20d84db002233f4676846312da3dbc5f985c71002002c50f40118002000c02c841b0b1609fc9658e8701ad003e001800107a60dd415a864b012a004400b800f09b6061400cc0950032028200bc00100b200141ba8423017a3662007c00300b2001400082b5001e00441e5846f012a0f4c1ba864b0e6e0be4232804d061a0b9410383eb08c614b4219900d187e03944a8833117e60efc009c067143d0046000801109b606140018059000a021c00082b5012a004c231852d0022136c1e983750c961cdc00c8a1f22ba0e1c01b801d133a267c4cb936705ea0bcc6e0897111be2ee44c08dd103d6130423b80570845004e001800100b2001400884db06120ad404a83d306ea192c39b862d0afe012c00984230b961fec4d2899f07ea25c42a3848a8027000c02c80050002004426d82b50c3615fc31683750e6e0f4c3b085310876287c2978c910b8e1c2400a87751f461332008c00300b2001400082b5012a0f4c1ba864b0e6e0044231852d0026108400b84230b9613cc3fd89a5133a267c1fe8dc11bb22494697817d1772341c8568bcd039a031c31c4017800601640008005056a0044009817508420254231852d07a60dd4325873705f2162c743842d01ae07fc2e393eb0e8e4d743fd91230706287c042899d133e268c17a82f326ce01141ed8d2f12e2391431c4013800601640008005010e0ad404a801108c614b411b83d306ea192c39b82f90636044400c8465143e0b4c2118037132e0ff411288cd0699004600782f90d4e0f1c85f400f878a4882002c00300021212001c8310002016400280030d86114432d800f0846282c00984630a4a00442e58601225e287c00b8de7191e31cc40b90d7091e0e843b980b70dbe4b841be842906a9005e02c8001001e108c0088a0b0026118c00b806b023600a42c04011800a000c361865b0022006c17d80228037000402c801b00d613340088581001e108c00984630a4a) (ReplayFast.packedGroup 6 0x136c36482010f762ec200fc0070022000400480a905aa0dbc26d401d8016001c0018001002e002412484db0b1a001c00882f905aa170c15f401980b2004c00080110006005c00485c70b96108c2be85770c362f9c1928f110a9e334408481a0802f001c0048293001a001402c8001002e002450f8019091e386419d84db007e108200cc00d00b2001c0098001000a005c004922f0846172c32d86d70e12136a00bc00700121b1c32d87730d72110c01140098022002c0008059010e003c006800500260dd42f58009003a118c296802108de00640bf848f002e30a442789a503c626744cf845d07f224944b88561006627a42ff4017801600040098059001a003c002801d08c614b400485eb06ea17442e7801701b6231c77c827d12de00aa00bc0110016004c000800f00b2173c2e8801902fe123c17d80210bd6005c00e846300120dd4177802709b61194210801f128a265c1078025179d007e0078005002614b44ac8c6f1dfe169468a401980160004009801d08c614b400f8011000a01640068007001e0004009800b143e00842f58017003a11bc231800906ea006470c838722ba00dc21084db0352267c4cb89a307f248d412a825912be234402283a100e500860098059001e001400580110002021c00e84630a5a00242f583750052108c2e58c29134a26744cf89971b8225c44af8bcf279e2eac0e58021069e05fc152848f0fba22e2014c00b000200340098059001e001400e84630a5a00242f583750052036c46391231df209f44b785d10b9e00ae0e593e9004900a60088001001601640078005010e0034009801d004205fc247853708b6118c00485eb06ea0bbc0148c29133a267c4cb8dc112e2237c5e793e9237227a420381f1114617fa014c0070b8e2d2c21640278022002c000801300b20034002800f010e173c2e8817f091e0bc4177834f00120dd467682d912de25b47e98dc112b60e3427189fa8043004c006800500b20004008800700160074231852d0012287c70c84db1042007a00ec0010026002c00380110bd6009c01080168013003c002800d00b2002c00880010026021c0048375003a108c2f585cb134a0ff4614899d1b822f3c66a8ccf08de265c46f89250a4e1dec3bc84f3039a00a4231802b02fe123c3ee82f101de21c42ff8995003500ae0088007010e004c00081cd143e1a0417a882100ae07bc26d402980260164007800b0002001400e84230b9630a44ce8dc106ea333c237802780221adc003401d800a0164006800f00160044043800100261dec3bc85eb06ea0074237802708c614b4014899d1b8224944638bcf13f607ac0e683f9005605fc247803301de17fc2b1402b800a003c00580010026118c296877b0ef2287c00f82f508ee0cdc31c4029800a003c0018059001600440008013010e007401384630a5a11bc3bd87790bd60dd48ae8de12666287c2e885cf071a05fc4308865091e21b430180f10052251463788c50ad210ac019402980160004006800f010e004c231846f0bd60dd44fd83f900660da2013c00b0026004400380218aee186c1b88020803b004c00780590016004400080070ee617ac1ba801d08c614b4013899d133e3704463895f179e0bac0f581cd00520d3c0bf848f05e200b4015827903de461c26d842d0daa1252016c011001605fc0b081b514c60e4405c402b80160004002800f010e0164006801306ea27ec296877b0ef217ac50383fb09c6283426386031f8100a60058011000e0004009800f00b20dd400e8027133a37045e781eb08c614b400f8477104202ba013c00500060004005808700b2004c0078011000e1dec3bc877306ea45746f09333143e171c2e88383071a0bec0bf842d06ca199c436818904d2023c2238ccd0d8208b4188401d8022079c0034013812a0042007c00b00021332006c00b00b2000c000827e8017002c3729047000d002e003866300161e9c00686c91b1203e424a83e70b29003602c800500020dd40058095001a108c29385cb003a0014003800100161e9c3318197091e1b5408a8539011a04c419d81a3084201242cc9236801b000400386631b5e123c00689c08017003c6b980590002001c00782bb0b0208043648a0b0016198c50f8013004e108c8a2811b0ee6118c640844900e9009e003800f1b121054011d0311b19004e003800100b2003c50f838705761a042c086c91416002c33187fd228a265c3b988d106b609440df90310045003e0038b6f000200140438059001e0dd4505800b0dee287c00984230a4e172c694899d132e2f844688027091e1a041d88e311b722dac01686f1008e30840aa8455116e382c1b1838904b9009e00280590002001c2118091003b375423740138002287c00783751416002c009848f0d0201640028087228a1acc898813f02820dfc4bc4013800e0be40488c35246a088c0d5828b1cca4bbc1e78105268603dc8b7400f800e2dbc002800100b2004c505800b143e00742478681004e108c05e80290f0a1e0c00791310d66065443b4029800201641d88375001608dc63e8b6b0ba617544d589a91b822fcc21287fc801f001400080090f061e142118375001608dc2928139001e193c3288dc111962494077856322a2182c07a402780b200042478a1f001644c435985fd025e176c2df401d800e004c61a92350356)) (q (ReplayFast.packedGroup 3 0x172c6b78dd3133a267c4cb83f507ee3764459897111be362483b84db018a006c00f8dd108be061400280010022000c00380091b12136c00b82d905f2013c32d935d24164834189855d03d609ac11e81bd02f6081c00a8123069613ba00fc0130002003402c868103c5006e002800f00b20004009877b0ef21964380801b028a47da00ec003000e002c00080170012092426d818f030900660068005001e016400980870022001c0008019002e11bc0048d6f133a267c6ec897112be007c00e8423004233b48dc84db13b20d4c17384208043003c006865904b21c1a00fc001000e005c004865b0ee6007400f848f0672) (ReplayFast.packedGroup 2 0x1c0048293001e016400680050016000c00380010026005c0048011002a35bc4ce899f1bb225c467684db049236247ba8422802b004c00580590006001c0008011002e287c00485cb0846092426d800d00b238640024011801e01640038005001a00040098a1f0032118c296801708de00243b9801d0846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477891 : (runProg 6 (evenMask 217) (s2477891,get4 s2477891 0) p2477891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h61 h90 h105 h112 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477891 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3182 u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z886 90),Z3945,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1705,Z2394⟩,⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4023,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1846,Z2568⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨(R u121 Z1255 121),Z4125,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z2002 71),Z2712⟩,⟨⟨(R u70 Z676 70),Z3841,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),(R u112 Z2255 112),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3247 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3967,Z931,Z931⟩,Z1742,(R u112 Z2418 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3489,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4043,Z1105,Z1105⟩,Z1881,Z2610⟩,⟨⟨Z568,Z3716,Z568,Z568⟩,⟨Z1333,Z4149,Z1333,Z1333⟩,(R u112 Z2054 112),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2276,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z3985,Z990,Z990⟩,Z1774,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u65 Z411 65),Z3557,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4076,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨Z599,Z3757,Z599,Z599⟩,⟨(R u28 Z1384 28),Z4165,(R u28 Z1384 28),(R u28 Z1384 28)⟩,(R (R Z2140 u44 44) u58 58),Z2770⟩,⟨⟨(R u112 Z772 112),Z3906,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1575,(R Z2326 u125 125),Z2859⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3372,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z4005,Z1034,Z1034⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2523 121)⟩,⟨⟨(R u90 Z466 90),Z3621,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨Z1202,Z4107,Z1202,Z1202⟩,(R u7 Z1962 7),Z2689⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,(R Z1453 u61 61),(R (R Z2191 u44 44) u59 59),Z2794⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1649 1),(R u112 Z2359 112),Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3199 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3951,Z902,Z902⟩,Z1716,Z2399⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z4028,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1850,Z2577⟩,⟨⟨Z521,Z3670,Z521,Z521⟩,⟨(R u121 Z1261 121),Z4129,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2011,(R Z2724 u61 61)⟩,⟨⟨Z686,Z3860,Z686,Z686⟩,Z1490,Z2259,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3292 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z3971,Z939,Z939⟩,Z1746,Z2422⟩,⟨⟨(R u1 Z373 1),Z3498,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4047,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1889,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z577 u92 92),Z3722,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1360,Z4153,Z1360,Z1360⟩,(R u57 Z2072 57),Z2756⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1539 32),Z2289,Z2844⟩⟩,⟨⟨⟨Z187,Z3325,Z187,Z187⟩,⟨Z1000,Z3991,Z1000,Z1000⟩,Z1780,Z2488⟩,⟨⟨Z428,Z3572,Z428,Z428⟩,⟨(R u71 Z1156 71),Z4081,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),Z2677⟩,⟨⟨Z609,Z3778,Z609,Z609⟩,(R u32 (R u28 Z1394 28) 32),Z2154,Z2780⟩,⟨⟨(R u1 Z795 1),Z3912,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1581 u96 96),Z2334,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3378,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4009,Z1041,Z1041⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2531 121)⟩,⟨⟨Z481,Z3629,Z481,Z481⟩,⟨(R Z1215 u96 96),Z4111,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1971 7),Z2693⟩,⟨⟨(R u6 Z642 6),Z3825,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1457,(R Z2196 u59 59),Z2801⟩,⟨⟨Z840,Z3932,Z840,Z840⟩,(R u65 Z1673 65),Z2363,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3957,Z913,Z913⟩,Z1724,(R u112 Z2409 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3456,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4033,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1864,Z2586⟩,⟨⟨Z527,Z3691,Z527,Z527⟩,⟨(R (R (R u90 Z1317 90) u92 92) u122 122),Z4134,(R (R (R u90 Z1317 90) u92 92) u122 122),(R (R (R u90 Z1317 90) u92 92) u122 122)⟩,(R Z2035 u48 48),Z2736⟩,⟨⟨(R u7 Z697 7),Z3864,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1512 90),Z2263,Z2823⟩⟩,⟨⟨⟨Z88,(R u128 (R u112 Z3298 112) 128),Z88,Z88⟩,⟨Z948,Z3975,Z948,Z948⟩,Z1752,Z2434⟩,⟨⟨(R u1 Z383 1),Z3506,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),Z4067,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),Z2624⟩,⟨⟨Z583,Z3739,Z583,Z583⟩,⟨(R (R Z1371 u92 92) u123 123),Z4157,(R (R Z1371 u92 92) u123 123),(R (R Z1371 u92 92) u123 123)⟩,(R u57 Z2080 57),Z2760⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,Z1547,(R Z2301 u61 61),Z2849⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3995,Z1004,Z1004⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨(R u90 Z450 90),Z3589,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1170,Z4086,Z1170,Z1170⟩,(R u70 Z1940 70),Z2681⟩,⟨⟨Z616,Z3786,Z616,Z616⟩,Z1429,(R Z2165 u105 105),Z2785⟩,⟨⟨(R u1 Z804 1),Z3918,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1585 u96 96),Z2339,(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4013,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1829,Z2547⟩,⟨⟨Z493,Z3644,Z493,Z493⟩,⟨(R u57 Z1232 57),Z4116,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1977 7),Z2697⟩,⟨⟨Z656,Z3829,Z656,Z656⟩,Z1465,(R (R Z2220 u105 105) u123 123),Z2805⟩,⟨⟨(R Z866 u26 26),Z3936,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u65 Z1685 65),(R u112 Z2368 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3236 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3961,Z925,Z925⟩,Z1731,(R u112 Z2413 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4038,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1875 u5 5),(R Z2592 u122 122)⟩,⟨⟨Z554,Z3710,Z554,Z554⟩,⟨(R (R (R u90 Z1321 90) u92 92) u122 122),Z4138,(R (R (R u90 Z1321 90) u92 92) u122 122),(R (R (R u90 Z1321 90) u92 92) u122 122)⟩,(R u112 Z2045 112),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3874,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,(R u112 Z2267 112),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u112 Z3307 112) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3979,Z952,Z952⟩,Z1768,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u65 Z396 65),Z3521,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4072,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),(R Z2641 u123 123)⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,⟨(R u32 (R u28 Z1380 28) 32),Z4161,(R u32 (R u28 Z1380 28) 32),(R u32 (R u28 Z1380 28) 32)⟩,Z2122,Z2765⟩,⟨⟨(R u32 Z751 32),Z3901,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1553,Z2317,Z2855⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3341,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4001,Z1022,Z1022⟩,Z1798,(R u57 Z2506 57)⟩,⟨⟨(R u90 Z457 90),Z3613,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u32 Z1181 32),Z4102,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1950 70),Z2685⟩,⟨⟨Z625,Z3801,Z625,Z625⟩,Z1440,(R Z2169 u122 122),Z2790⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1611 32) u64 64),(R Z2353 u48 48),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3410,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4018,Z1057,Z1057⟩,Z1837,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z504,Z3653,Z504,Z504⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4120,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u71 Z1993 71),Z2703⟩,⟨⟨(R u70 Z668 70),Z3835,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1476 u125 125),Z2251,Z2809⟩,⟨⟨Z878,Z3941,Z878,Z878⟩,Z1696,Z2374,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z889 90),Z3946,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1707,Z2395⟩,⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4025,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,Z2570⟩,⟨⟨Z513,Z3663,Z513,Z513⟩,⟨(R u121 Z1257 121),Z4126,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z2003 71),Z2713⟩,⟨⟨(R u70 Z677 70),Z3854,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,(R u112 Z2256 112),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z3968,Z933,Z933⟩,Z1743,Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4044,Z1110,Z1110⟩,Z1883,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z574 u92 92),Z3718,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1339,Z4150,Z1339,Z1339⟩,Z2060,Z2753⟩,⟨⟨(R u71 Z720 71),Z3879,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1535 32),Z2277,Z2840⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z993,Z3986,Z993,Z993⟩,Z1775,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R Z417 u105 105),Z3559,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1152 71),Z4078,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1920 6),Z2674⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u28 Z1385 28),Z4166,(R u28 Z1385 28),(R u28 Z1385 28)⟩,(R (R Z2141 u44 44) u58 58),Z2771⟩,⟨⟨(R u112 Z778 112),Z3909,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1576,(R (R Z2327 u105 105) u125 125),Z2862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3373,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4006,Z1035,Z1035⟩,(R Z1821 u44 44),(R u121 Z2525 121)⟩,⟨⟨Z469,Z3623,Z469,Z469⟩,⟨(R Z1210 u96 96),Z4108,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),(R (R Z2193 u44 44) u59 59),Z2796⟩,⟨⟨(R u65 Z832 65),Z3929,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1653 1),Z2360,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3200 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3952,Z905,Z905⟩,Z1720,Z2401⟩,⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4029,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1851,Z2579⟩,⟨⟨Z522,Z3671,Z522,Z522⟩,⟨(R u90 Z1300 90),Z4130,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z2017,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3861,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1491,(R u112 Z2260 112),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u112 Z3293 112) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z3972,Z942,Z942⟩,Z1748,Z2424⟩,⟨⟨(R u1 Z376 1),Z3500,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4063,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨(R Z578 u92 92),Z3724,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨Z1365,Z4154,Z1365,Z1365⟩,(R u57 Z2074 57),Z2757⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1541 32),Z2291,Z2845⟩⟩,⟨⟨⟨Z188,Z3327,Z188,Z188⟩,⟨(R Z1001 u92 92),Z3992,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨Z434,Z3575,Z434,Z434⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,(R u6 Z1925 6),Z2678⟩,⟨⟨Z610,Z3780,Z610,Z610⟩,(R u28 Z1395 28),Z2158,Z2782⟩,⟨⟨(R u1 Z798 1),Z3915,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1582 u96 96),Z2335,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4010,Z1043,Z1043⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨Z1216,Z4112,Z1216,Z1216⟩,(R u7 Z1973 7),Z2694⟩,⟨⟨(R u6 Z650 6),Z3826,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,Z2214,Z2802⟩,⟨⟨Z845,Z3933,Z845,Z845⟩,(R u65 Z1676 65),Z2365,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3958,Z916,Z916⟩,Z1725,(R u112 Z2410 112)⟩,⟨⟨Z315,Z3465,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4034,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1866,(R Z2588 u122 122)⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,⟨(R (R (R u90 Z1318 90) u92 92) u122 122),Z4135,(R (R (R u90 Z1318 90) u92 92) u122 122),(R (R (R u90 Z1318 90) u92 92) u122 122)⟩,(R u112 Z2039 112),Z2738⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u90 Z1513 90),Z2264,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3301 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z3976,Z949,Z949⟩,Z1754,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u1 Z385 1),Z3510,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4068,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),Z2626⟩,⟨⟨Z584,Z3742,Z584,Z584⟩,⟨(R (R Z1372 u92 92) u123 123),Z4158,(R (R Z1372 u92 92) u123 123),(R (R Z1372 u92 92) u123 123)⟩,(R u57 Z2081 57),Z2761⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,Z1549,(R Z2302 u61 61),Z2850⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1006,Z3996,Z1006,Z1006⟩,Z1794,(R u57 Z2499 57)⟩,⟨⟨Z451,Z3591,Z451,Z451⟩,⟨(R u32 Z1172 32),Z4087,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨Z618,Z3787,Z618,Z618⟩,Z1430,(R (R Z2166 u105 105) u122 122),Z2786⟩,⟨⟨(R u1 Z806 1),Z3919,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),Z2346,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4014,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1832,Z2551⟩,⟨⟨Z495,Z3645,Z495,Z495⟩,⟨(R u57 Z1234 57),Z4117,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),Z2698⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,(R Z2221 u123 123),Z2806⟩,⟨⟨(R u90 Z873 90),Z3937,(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1687 u105 105),(R u112 Z2369 112),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3237 u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3962,Z926,Z926⟩,Z1733,(R u112 Z2414 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3471,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4039,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1876 u5 5),(R Z2593 u122 122)⟩,⟨⟨Z557,Z3712,Z557,Z557⟩,⟨Z1322,Z4139,Z1322,Z1322⟩,(R u112 Z2048 112),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u90 Z1525 90),(R u112 Z2268 112),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R Z3312 u96 96) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z956 28),Z3980,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1769,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u65 Z399 65),Z3524,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4073,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),(R Z2642 u123 123)⟩,⟨⟨Z592,Z3750,Z592,Z592⟩,⟨(R u32 (R u28 Z1381 28) 32),Z4162,(R u32 (R u28 Z1381 28) 32),(R u32 (R u28 Z1381 28) 32)⟩,Z2124,Z2766⟩,⟨⟨(R Z761 u48 48),Z3902,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1571,(R (R Z2323 u105 105) u125 125),Z2856⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3351,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4002,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,(R u121 Z2516 121)⟩,⟨⟨(R u90 Z459 90),Z3616,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1190,Z4103,Z1190,Z1190⟩,(R u70 Z1951 70),Z2686⟩,⟨⟨(R Z627 u69 69),Z3803,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),Z2170,Z2791⟩,⟨⟨(R u65 Z824 65),Z3925,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1640,(R u112 Z2356 112),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3412,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4020,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1839,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z506,Z3654,Z506,Z506⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4121,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨(R u70 Z670 70),Z3837,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),Z2252,Z2810⟩,⟨⟨(R u90 Z880 90),Z3942,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1699,Z2380,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z3949,Z894,Z894⟩,Z1710,Z2396⟩,⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4026,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,Z2571⟩,⟨⟨Z516,Z3665,Z516,Z516⟩,⟨(R u121 Z1258 121),Z4127,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z2004 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3858,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1484 32),Z2257,Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3969,Z935,Z935⟩,Z1744,Z2420⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4045,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1884,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z575,Z3719,Z575,Z575⟩,⟨(R Z1348 u59 59),Z4151,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2067 57),Z2754⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1537 32),Z2278,Z2841⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨(R Z998 u92 92),Z3987,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1777,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z421,Z3560,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),Z2675⟩,⟨⟨(R Z602 u5 5),Z3775,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u32 (R u28 Z1392 28) 32),Z4167,(R u32 (R u28 Z1392 28) 32),(R u32 (R u28 Z1392 28) 32)⟩,(R Z2142 u58 58),Z2776⟩,⟨⟨(R Z786 u96 96),Z3910,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1578,(R (R Z2328 u105 105) u125 125),Z2863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3375,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4007,Z1037,Z1037⟩,(R Z1822 u52 52),(R u121 Z2528 121)⟩,⟨⟨Z474,Z3625,Z474,Z474⟩,⟨(R Z1213 u96 96),Z4109,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1967 7),Z2691⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1455,(R (R Z2194 u44 44) u59 59),Z2797⟩,⟨⟨(R u65 Z834 65),Z3930,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1661,Z2361,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3209 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3955,Z907,Z907⟩,Z1721,(R Z2404 u48 48)⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4030,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,Z2580⟩,⟨⟨Z524,Z3689,Z524,Z524⟩,⟨(R u90 Z1301 90),Z4131,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z2023,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3862,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1496 32),(R u112 Z2261 112),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3295 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3973,Z945,Z945⟩,Z1749,Z2425⟩,⟨⟨(R u1 Z379 1),Z3501,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4065,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,Z2621⟩,⟨⟨(R Z579 u92 92),Z3733,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R Z1369 u92 92),Z4155,(R Z1369 u92 92),(R Z1369 u92 92)⟩,(R u57 Z2076 57),Z2758⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),(R Z2297 u61 61),Z2846⟩⟩,⟨⟨⟨Z189,Z3328,Z189,Z189⟩,⟨(R Z1002 u92 92),Z3993,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨(R Z442 u26 26),Z3581,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,Z1926,Z2679⟩,⟨⟨Z612,Z3782,Z612,Z612⟩,(R u28 (R Z1399 u26 26) 28),Z2161,Z2783⟩,⟨⟨(R u1 Z800 1),Z3916,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1583 u96 96),Z2336,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4011,Z1045,Z1045⟩,Z1826,Z2537⟩,⟨⟨Z487,Z3639,Z487,Z487⟩,⟨(R u57 Z1229 57),Z4113,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1974 7),Z2695⟩,⟨⟨(R u6 Z651 6),Z3827,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,(R (R Z2217 u105 105) u123 123),Z2803⟩,⟨⟨Z849,Z3934,Z849,Z849⟩,(R u65 Z1679 65),(R u112 Z2366 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3959,Z919,Z919⟩,Z1727,(R u112 Z2411 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3467,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4036,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,(R Z2589 u122 122)⟩,⟨⟨Z529,Z3707,Z529,Z529⟩,⟨(R (R (R u90 Z1319 90) u92 92) u122 122),Z4136,(R (R (R u90 Z1319 90) u92 92) u122 122),(R (R (R u90 Z1319 90) u92 92) u122 122)⟩,(R u112 Z2042 112),Z2739⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u90 Z1514 90),Z2265,Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u112 Z3302 112) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z3977,Z950,Z950⟩,Z1760,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u1 Z386 1),Z3517,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4070,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1902 u69 69),Z2630⟩,⟨⟨Z586,Z3743,Z586,Z586⟩,⟨(R (R Z1373 u92 92) u123 123),Z4159,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R u57 Z2083 57),Z2762⟩,⟨⟨(R u32 Z742 32),Z3897,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1550,Z2304,Z2853⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3337,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z3997,Z1013,Z1013⟩,Z1795,(R u57 Z2502 57)⟩,⟨⟨(R u90 Z453 90),Z3593,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1176,Z4088,Z1176,Z1176⟩,(R u70 Z1944 70),Z2683⟩,⟨⟨Z619,Z3789,Z619,Z619⟩,Z1433,(R (R Z2167 u105 105) u122 122),Z2787⟩,⟨⟨(R u1 Z809 1),Z3920,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 (R u28 Z1592 28) 32),Z2348,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z4015,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1833,Z2560⟩,⟨⟨Z501,Z3651,Z501,Z501⟩,⟨(R u57 Z1235 57),Z4118,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1988 71),Z2699⟩,⟨⟨(R u70 Z664 70),Z3831,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,(R (R Z2222 u105 105) u123 123),Z2807⟩,⟨⟨Z875,Z3938,Z875,Z875⟩,Z1693,(R u112 Z2371 112),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3245 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3965,Z928,Z928⟩,Z1736,(R u112 Z2415 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4041,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,Z2594⟩,⟨⟨Z562,Z3713,Z562,Z562⟩,⟨(R u28 Z1324 28),Z4147,(R u28 Z1324 28),(R u28 Z1324 28)⟩,Z2049,(R Z2750 u125 125)⟩,⟨⟨Z709,Z3876,Z709,Z709⟩,(R u90 Z1526 90),Z2269,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z974 u52 52),Z3981,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1772,(R u112 Z2474 112)⟩,⟨⟨(R u65 Z405 65),Z3553,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4074,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1914 6),(R Z2644 u123 123)⟩,⟨⟨Z593,Z3754,Z593,Z593⟩,⟨(R u32 (R u28 Z1382 28) 32),Z4163,(R u32 (R u28 Z1382 28) 32),(R u32 (R u28 Z1382 28) 32)⟩,Z2135,Z2767⟩,⟨⟨Z766,Z3904,Z766,Z766⟩,Z1572,(R Z2324 u105 105),Z2857⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3352,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4003,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1800,(R u121 Z2519 121)⟩,⟨⟨Z460,Z3619,Z460,Z460⟩,⟨Z1193,Z4104,Z1193,Z1193⟩,Z1952,Z2687⟩,⟨⟨(R Z628 u69 69),Z3805,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),Z2181,Z2792⟩,⟨⟨(R u65 Z826 65),Z3926,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1644 1),(R u112 Z2357 112),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1840,(R Z2566 u58 58)⟩,⟨⟨Z507,Z3656,Z507,Z507⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4122,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u71 Z1999 71),Z2706⟩,⟨⟨(R u70 Z673 70),Z3839,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),Z2253,Z2811⟩,⟨⟨(R u90 Z882 90),Z3943,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1701,Z2382,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3198 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3950,Z898,Z898⟩,Z1715,Z2398⟩,⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,Z2573⟩,⟨⟨Z519,Z3668,Z519,Z519⟩,⟨(R u121 Z1260 121),Z4128,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2005,(R Z2722 u61 61)⟩,⟨⟨Z682,Z3859,Z682,Z682⟩,(R u32 Z1485 32),Z2258,Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3970,Z937,Z937⟩,Z1745,Z2421⟩,⟨⟨(R u1 Z370 1),Z3496,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4046,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z576 u92 92),Z3721,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1359,Z4152,Z1359,Z1359⟩,(R u57 Z2070 57),Z2755⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1538 32),Z2281,Z2843⟩⟩,⟨⟨⟨Z162,Z3323,Z162,Z162⟩,⟨(R Z999 u92 92),Z3988,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1778,(R u112 Z2483 112)⟩,⟨⟨Z425,Z3561,Z425,Z425⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),Z2676⟩,⟨⟨Z607,Z3776,Z607,Z607⟩,(R u32 (R u28 Z1393 28) 32),(R (R Z2143 u44 44) u58 58),Z2777⟩,⟨⟨Z792,Z3911,Z792,Z792⟩,Z1579,Z2329,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3376,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4008,Z1039,Z1039⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨Z478,Z3627,Z478,Z478⟩,⟨(R Z1214 u96 96),Z4110,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u7 Z1968 7),Z2692⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1456,(R (R Z2195 u44 44) u59 59),Z2800⟩,⟨⟨(R u65 Z837 65),Z3931,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1670 65),Z2362,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z3956,Z911,Z911⟩,Z1722,(R Z2406 u48 48)⟩,⟨⟨(R u71 Z313 71),Z3447,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1860,Z2583⟩,⟨⟨Z526,Z3690,Z526,Z526⟩,⟨(R u90 Z1312 90),Z4133,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R Z2033 u48 48),Z2729⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1497 32),(R u112 Z2262 112),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 (R u112 Z3296 112) 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3974,Z947,Z947⟩,Z1751,Z2427⟩,⟨⟨(R u1 Z382 1),Z3505,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1126 7),Z4066,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,Z2623⟩,⟨⟨Z580,Z3735,Z580,Z580⟩,⟨(R (R Z1370 u92 92) u123 123),Z4156,(R (R Z1370 u92 92) u123 123),(R (R Z1370 u92 92) u123 123)⟩,(R u57 Z2078 57),Z2759⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),(R Z2299 u61 61),Z2847⟩⟩,⟨⟨⟨Z190,Z3331,Z190,Z190⟩,⟨(R Z1003 u92 92),Z3994,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z448,Z3583,Z448,Z448⟩,⟨(R u32 Z1168 32),Z4085,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨Z613,Z3784,Z613,Z613⟩,Z1428,(R (R Z2164 u105 105) u122 122),Z2784⟩,⟨⟨(R u1 Z802 1),Z3917,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1584 u96 96),Z2337,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4012,Z1048,Z1048⟩,Z1828,Z2541⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,⟨(R u57 Z1231 57),Z4114,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),Z2696⟩,⟨⟨(R u6 Z653 6),Z3828,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,(R (R Z2219 u105 105) u123 123),Z2804⟩,⟨⟨Z858,Z3935,Z858,Z858⟩,(R u65 Z1682 65),(R u112 Z2367 112),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3960,Z921,Z921⟩,Z1730,(R u112 Z2412 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4037,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u28 Z535 28),Z3708,(R u28 Z535 28),(R u28 Z535 28)⟩,⟨(R (R u90 Z1320 90) u122 122),Z4137,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z2043,Z2745⟩,⟨⟨(R u7 Z703 7),Z3873,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,(R u112 Z2266 112),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R u112 Z3304 112) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3978,Z951,Z951⟩,Z1763,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z391,Z3519,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4071,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,Z2639⟩,⟨⟨Z587,Z3746,Z587,Z587⟩,⟨(R Z1374 u123 123),Z4160,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2117,Z2764⟩,⟨⟨(R u32 Z745 32),Z3900,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1552,Z2311,Z2854⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3339,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z3998,Z1019,Z1019⟩,Z1797,(R u57 Z2503 57)⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨(R u32 Z1178 32),Z4089,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1949 70),Z2684⟩,⟨⟨Z622,Z3791,Z622,Z622⟩,Z1439,(R (R Z2168 u105 105) u122 122),Z2788⟩,⟨⟨(R u1 Z811 1),Z3921,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 (R u28 Z1598 28) 32),(R Z2351 u48 48),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z4017,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1835,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z503,Z3652,Z503,Z503⟩,⟨(R Z1237 u26 26),Z4119,(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨(R u70 Z667 70),Z3833,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1471,(R u112 Z2250 112),Z2808⟩,⟨⟨(R u90 Z876 90),Z3940,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1695,Z2372,Z3158⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3246 128),Z35,Z35⟩,⟨Z929,Z3966,Z929,Z929⟩,Z1741,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4042,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2607⟩,⟨⟨Z564,Z3715,Z564,Z564⟩,⟨(R u28 Z1327 28),Z4148,(R u28 Z1327 28),(R u28 Z1327 28)⟩,(R u112 Z2051 112),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1531 u96 96),Z2273,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z3982,Z981,Z981⟩,Z1773,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u65 Z408 65),Z3555,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4075,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨Z596,Z3756,Z596,Z596⟩,⟨(R u28 Z1383 28),Z4164,(R u28 Z1383 28),(R u28 Z1383 28)⟩,(R (R Z2138 u44 44) u58 58),Z2768⟩,⟨⟨(R u112 Z769 112),Z3905,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1573,(R (R Z2325 u105 105) u125 125),Z2858⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,Z1812,(R u121 Z2522 121)⟩,⟨⟨(R u90 Z463 90),Z3620,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1196,Z4106,Z1196,Z1196⟩,Z1958,Z2688⟩,⟨⟨(R Z630 u69 69),Z3806,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1452 u61 61),Z2188,Z2793⟩,⟨⟨(R u65 Z828 65),Z3927,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1647 1),(R u112 Z2358 112),Z2904⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4022,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1841,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z510,Z3658,Z510,Z510⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4123,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u71 Z2000 71),Z2707⟩,⟨⟨(R u70 Z674 70),Z3840,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1479 u125 125),(R u112 Z2254 112),Z2812⟩,⟨⟨Z884,Z3944,Z884,Z884⟩,Z1704,Z2393,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477891 ok2477891)
