import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2470577 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 116558433779736) (lf 125906229469349) (lf 125906229469349)) (lf 55530505183301) (lf 1585320401457250336)) (node (node (lf 385031) (lf 3473749) (lf 385031) (lf 385031)) (node (lf 95669055742114) (lf 15302393956) (lf 95669055742114) (lf 95669055742114)) (lf 128107132035209) (lf 128108608430249)) (node (node (lf 30238650343447) (lf 3424633) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 114912858317001) (lf 13577312605488510795824)) (node (node (lf 1302559) (lf 11274616839) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 136903762026697) (lf 3514795))) (node (node (node (lf 1597587) (lf 3227961) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 11275026472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7822338331541218279556) (lf 6778806339)) (node (node (lf 1187857) (lf 3342685) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 123159530176596) (lf 15906250925) (lf 15906250925)) (lf 630859) (lf 1958125)) (node (node (lf 118208171532435) (lf 3408255) (lf 118208171532435) (lf 118208171532435)) (lf 11363464594523139899412) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 14966841503) (lf 737287) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 52232909905947) (lf 3260687))) (node (node (node (lf 581639) (lf 3359043) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 126455917625396) (lf 1384489) (lf 1384489)) (lf 118210990497987) (lf 128108474179749)) (node (node (lf 3422773267) (lf 3375461) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 16107044954) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 13429788191944442740780)) (node (node (lf 10330428900450345582600) (lf 12080685108) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579666835947542) (lf 14295793812) (lf 16712007896)) (node (node (lf 8265006124671624773776) (lf 11274616849) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691323553) (lf 8389304397) (lf 3522841))) (node (node (node (lf 630801) (lf 3457353) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 1572922) (lf 128104447402149) (lf 128104447402149)) (lf 1477224663142154308) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914660876304) (lf 16107143280) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14966972615) (lf 7449927727)) (node (node (lf 10604478619) (lf 15033475168) (lf 10604478619) (lf 10604478619)) (lf 31339638497305) (lf 118761685827734) (lf 141303889002688)) (node (node (lf 29139809902627) (lf 15033171985) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 52232909938719) (lf 3211559)))) (node (node (node (node (lf 286727) (lf 3424565) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 125354526933016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926681079912863791333380) (lf 141302345490641)) (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 1572988) (lf 7315234859) (lf 7315234859)) (lf 8560262138234951729288) (lf 136904835899593)) (node (node (lf 47832447049751) (lf 3539321) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 2080595991) (lf 12214255623) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 123709622395033) (lf 3211529))) (node (node (node (lf 73733) (lf 3391803) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 131952670539816) (lf 100616656707747) (lf 100616656707747)) (lf 43435608825923) (lf 13060754226330580041762)) (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 16040681643)) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617949332) (lf 6107586627) (lf 679987)) (node (node (lf 10625473221738958618640) (lf 15301640199) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228309039) (lf 8389402715) (lf 3195157))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 31339370061863) (lf 12214288438) (lf 31339370061863) (lf 31339370061863)) (lf 127008023060679) (lf 127558718357668)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (lf 7449731147) (lf 15906676941)) (node (node (lf 7969714099905612644488) (lf 1089594) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 52232641470487) (lf 7449862207)) (node (node (lf 3422855203) (lf 12215001142) (lf 3422855203) (lf 3422855203)) (lf 141300197728433) (lf 12839492371139302883356) (lf 3277083))) (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (node (lf 792726454291169416) (lf 737338) (lf 792726454291169416) (lf 792726454291169416)) (lf 1477224663142154248) (lf 1071984270166769830)) (node (node (lf 117108525670547) (lf 3457393) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 1712209) (lf 16175194287)) (node (node (lf 237595) (lf 15436128358) (lf 237595) (lf 237595)) (lf 11511025036863824265240) (lf 119311441764553) (lf 3195139)) (node (node (lf 55528357437477) (lf 16107044881) (lf 55528357437477) (lf 55528357437477)) (lf 97322144410151951708749891) (lf 6376054815) (lf 3408169)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 10201563160) (lf 30239321546787) (lf 30239321546787)) (lf 125907571876035) (lf 123709622460577)) (node (node (lf 1695889) (lf 3539287) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 123158724870216) (lf 4094009381) (lf 4094009381)) (lf 1486230763086635074) (lf 136905372803241)) (node (node (lf 84023517546408279781031942) (lf 3391869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661834789) (lf 132506252353737) (lf 132507057856689)) (node (node (lf 6375596055) (lf 1572871) (lf 6375596055) (lf 6375596055)) (lf 11658900734477227884572) (lf 8265118743802991411352) (lf 3195149))) (node (node (node (lf 1122437) (lf 3195197) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 12080070708) (lf 127005875314855) (lf 127005875314855)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 125358687682646) (lf 7449485359) (lf 7449485359)) (lf 14027432139) (lf 62129722662989)) (node (node (lf 31337759301653) (lf 139269) (lf 31337759301653) (lf 31337759301653)) (lf 1499191) (lf 5704933445) (lf 25233924152)) (node (node (lf 123705863954585) (lf 16107044871) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372703) (lf 6107602973) (lf 3211543))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89462576903014139050622984) (lf 117659958689846) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023109831) (lf 61029808365639)) (node (node (lf 46732801122323) (lf 3506535) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 100949364644900102929465414) (lf 1080994217999302828)) (node (node (lf 972865490711117960) (lf 13422862408) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 1540282755446358038) (lf 210014103650366)) (node (node (lf 6644097059) (lf 1573009) (lf 6644097059) (lf 6644097059)) (lf 1153027620231151792) (lf 53332690034767) (lf 3277089))) (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (node (lf 1044931881915941000) (lf 16107044922) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 117110136316053) (lf 3391859) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 62128917192783) (lf 16040911023)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 136904298930391) (lf 3260675)) (node (node (lf 88255274378863047984037892) (lf 1015825) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 111063963566275) (lf 123160269340878) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 12886278184) (lf 56628540153895) (lf 56628540153895)) (lf 117111747322053) (lf 1153045214564843680)) (node (node (lf 1433759) (lf 3178845) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 136352864600136) (lf 11611234469) (lf 11611234469)) (lf 13758980291) (lf 8855486620552901755048)) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 8855446076609772716176) (lf 9445818464107210014928)) (node (node (lf 14966595743) (lf 14227767303) (lf 14966595743) (lf 14966595743)) (lf 105565801316524) (lf 9150593986187708924056) (lf 3326221))) (node (node (node (lf 1105927) (lf 3277119) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 117659824472116) (lf 127005875364007) (lf 127005875364007)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 3422724115) (lf 3162467) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 14362312790) (lf 4228243495) (lf 4228243495)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 84626873552489231146975240) (lf 10201636888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638307680279) (lf 1531270608053633044) (lf 141303956185305)) (node (node (lf 123708011454621) (lf 1015815) (lf 123708011454621) (lf 123708011454621)) (lf 105015575691422) (lf 8389402709) (lf 3408153))) (node (node (node (lf 7379382255801213173892) (lf 3342663) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145800) (lf 126456051843126) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1646665) (lf 1612349146651181094)) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 131956831289446) (lf 62125695688745) (lf 62125695688745)) (lf 16040730831) (lf 62129856897071)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 119311441649815) (lf 141303956119745)) (node (node (lf 11476967587) (lf 14362001425) (lf 11476967587) (lf 11476967587)) (lf 1153027620096835744) (lf 6510338127) (lf 3195173))) (node (node (node (lf 253969) (lf 3277139) (lf 253969) (lf 253969)) (node (lf 1342097980676988962) (lf 14228652116) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421747) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 136903762043033) (lf 3350935)) (node (node (lf 99517413499043) (lf 100065759117336) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715075) (lf 1843297) (lf 3260715))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 123710025179345)) (node (node (lf 647175) (lf 3490133) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 15436611686) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 136905372803301)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 123709085573325) (lf 1657386792661942320)) (node (node (lf 2214846487) (lf 11275395112) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 119311307448473) (lf 3547567))) (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412634141899923931268) (lf 6778806307)) (node (node (lf 139273) (lf 3162463) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 16040960203)) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172608667668) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 8191210140627843104918) (lf 1106010) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341815) (lf 12765570287405265141786) (lf 3293455))) (node (node (node (lf 1122439) (lf 3457347) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 131953475846196) (lf 26940786663461) (lf 26940786663461)) (lf 127007083520195) (lf 130307497435301)) (node (node (lf 5570256915) (lf 3391845) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 16643981402) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 16175177957)) (node (node (lf 88520954929301) (lf 12214255621) (lf 88520954929301) (lf 88520954929301)) (lf 11437233557518980268054) (lf 118761551593620) (lf 140754200363224)) (node (node (lf 1335331) (lf 12080021521) (lf 1335331) (lf 1335331)) (lf 141300197744817) (lf 8389304349) (lf 3162395))) (node (node (node (lf 237573) (lf 3490121) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 13422362682) (lf 128104984289447) (lf 128104984289447)) (lf 12101424440460528091144) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 3375473) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 16644014200) (lf 106114751783081) (lf 106114751783081)) (lf 16040714439) (lf 13503521126143398363182)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 999917878962077846) (lf 141303352131776)) (node (node (lf 55528088969251) (lf 15033573472) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 6376087631) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 126454038577176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681115943859833552900) (lf 123710025113761)) (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769480) (lf 136904835899561)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 123709085556937) (lf 132507192074449)) (node (node (lf 4228112411) (lf 12214919222) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 136904298930329) (lf 3227913))) (node (node (node (lf 172037) (lf 3440955) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 136350717116456) (lf 127004935774371) (lf 127004935774371)) (lf 47833655337027) (lf 1876069)) (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 14228095060) (lf 1433647) (lf 1433647)) (lf 630853) (lf 130857723052202)) (node (node (lf 7896026205551422750854) (lf 57349) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148048020) (lf 6107586579) (lf 203416228479026)) (node (node (lf 10625756950164884652048) (lf 15301927012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4228309023) (lf 6510305309) (lf 3227925))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 12886392886) (lf 26940786663433) (lf 26940786663433)) (lf 118211393151171) (lf 129757741613220)) (node (node (lf 29138736029715) (lf 3408231) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (lf 6375989319) (lf 15906676909)) (node (node (lf 972865490711134356) (lf 1572869) (lf 972865490711134356) (lf 972865490711134356)) (lf 12752183462) (lf 47834326425623) (lf 25636487262)) (node (node (lf 6644080675) (lf 475153) (lf 6644080675) (lf 6644080675)) (lf 141300197728417) (lf 12839492374437837766684) (lf 3178785))) (node (node (node (lf 630813) (lf 3244363) (lf 630813) (lf 630813)) (node (lf 1044931881915957412) (lf 15033172026) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1477224663142137864) (lf 127558852591782)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 62127843434573) (lf 132507192058063)) (node (node (lf 2214830101) (lf 16107044869) (lf 2214830101) (lf 2214830101)) (lf 11511308765289750364184) (lf 136903762043093) (lf 3219847)) (node (node (lf 55528894308389) (lf 16107315312) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 105784551419033653416149022) (lf 3424553)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289283) (lf 1153045214564909264)) (node (node (lf 1302663) (lf 3359067) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 125357748158536) (lf 7315234853) (lf 7315234853)) (lf 1486237360290627659) (lf 132506789159081)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 8265082710607389065360) (lf 141303419347153)) (node (node (lf 6375858207) (lf 1572999) (lf 6375858207) (lf 6375858207)) (lf 11658900734476825231388) (lf 9150593986187843240088) (lf 3244301))) (node (node (node (lf 1220741) (lf 3277117) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 12886376500) (lf 100617059360931) (lf 100617059360931)) (lf 56630687899719) (lf 1603340847750594628)) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (lf 13758980293) (lf 62129722662957)) (node (node (lf 18143619768329) (lf 1187845) (lf 18143619768329) (lf 18143619768329)) (lf 34638441930775) (lf 5704933397) (lf 25233924152)) (node (node (lf 123708011454623) (lf 16107233392) (lf 123708011454623) (lf 123708011454623)) (lf 105565935550638) (lf 8389353549) (lf 3227927))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218145828) (lf 12214550582) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7896134315035445444742) (lf 56631493189671)) (node (node (lf 29139004497941) (lf 3539303) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 131956697071716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448523) (lf 1957999)) (node (node (lf 1269787) (lf 14227767301) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 1540278906820018198) (lf 210014103650366)) (node (node (lf 6644129827) (lf 13422362641) (lf 6644129827) (lf 6644129827)) (lf 1153027620231151776) (lf 6510338139) (lf 3359011))) (node (node (node (lf 1679517) (lf 3211601) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 16643981370) (lf 1400875) (lf 1400875)) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 117110136348821) (lf 3424627) (lf 117110136348821) (lf 117110136348821)) (lf 8855234388183685070992) (lf 53331750395977) (lf 1974385)) (node (node (lf 237589) (lf 1015813) (lf 237589) (lf 237589)) (lf 34638576115739) (lf 123709622509721) (lf 3285391)) (node (node (lf 88255274414894044026257412) (lf 1187964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1613893) (lf 123160269340830) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 109962437656616) (lf 56628003266595) (lf 56628003266595)) (lf 125907840344261) (lf 9445746397715736690848)) (node (node (lf 1695903) (lf 3195229) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 13422788680) (lf 12684992683) (lf 12684992683)) (lf 13893198019) (lf 9150634525732254580904)) (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782372) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 105565801316508) (lf 6376087579) (lf 3162383))) (node (node (node (lf 73735) (lf 3309887) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 12080332852) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 98531217785703672605851654) (lf 1603340847750348836)) (node (node (lf 5570207763) (lf 3195235) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 15033172058) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 68726792429613)) (node (node (lf 10330428900450345598996) (lf 11274616837) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 30239992635415) (lf 14497259716) (lf 140754200363224)) (node (node (lf 123708011454617) (lf 1106044) (lf 123708011454617) (lf 123708011454617)) (lf 106115691421873) (lf 6510256157) (lf 3424537))) (node (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218129416) (lf 131953610063926) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 44535120453701) (lf 1612345298024710182)) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 136354877866086) (lf 62125695672361) (lf 62125695672361)) (lf 13893198023) (lf 7584211023)) (node (node (lf 10404224882845128286226) (lf 737285) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772715033) (lf 122609976533143) (lf 141303419248833)) (node (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 6510338079) (lf 3227941))) (node (node (node (lf 385041) (lf 3375445) (lf 385041) (lf 385041)) (node (lf 11745468587) (lf 14362869846) (lf 11745468587) (lf 11745468587)) (lf 119311039013061) (lf 132506789404841)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 123709622493385) (lf 3416479)) (node (node (lf 125906229436579) (lf 10201022488) (lf 125906229436579) (lf 125906229436579)) (lf 55530505150531) (lf 6510338129) (lf 3309867))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 10201284632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042086981) (lf 141302345490649)) (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 16107700336) (lf 3020251173) (lf 3020251173)) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 47832447000599) (lf 3473785) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 123709085573321) (lf 1657386792527724592)) (node (node (lf 4228128799) (lf 12080021511) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 136903762026649) (lf 3383707))) (node (node (node (lf 873787397950718084) (lf 3309881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 125355600674856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 270353) (lf 3211615) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 126458065109076) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 1941707)) (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 5839151171) (lf 811091)) (node (node (lf 1318945) (lf 15033171975) (lf 1318945) (lf 1318945)) (lf 4228341807) (lf 6510305365) (lf 3326223))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 136351522422836) (lf 31338833174565) (lf 31338833174565)) (lf 118211393167559) (lf 129757943210180)) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1015898) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 16175177933)) (node (node (lf 119307280507029) (lf 12214902838) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835849238) (lf 1761367) (lf 8389500989)) (node (node (lf 2617548835) (lf 12080783412) (lf 2617548835) (lf 2617548835)) (lf 141300197744801) (lf 12839366270349736509468) (lf 3195163))) (node (node (node (lf 368645) (lf 3539273) (lf 368645) (lf 368645)) (node (lf 128104447402121) (lf 14227767354) (lf 128104447402121) (lf 128104447402121)) (lf 12101424440460528091144) (lf 130857454854342)) (node (node (lf 117108257235091) (lf 3408241) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 16040845519) (lf 16175194343)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 122060220711062) (lf 3162371)) (node (node (lf 55528894275619) (lf 15301640209) (lf 55528894275619) (lf 55528894275619)) (lf 5570617411) (lf 6376087583) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 131951596797976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 112713432342723) (lf 141302345490593)) (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 117661166649416) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339638579237) (lf 132505178579145) (lf 132507191877809)) (node (node (lf 6375596059) (lf 475143) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 136903761928345) (lf 3293449))) (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 11275305000) (lf 100617059377319) (lf 100617059377319)) (lf 56629748359235) (lf 59930162520101)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 14362034262) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 1941613)) (node (node (lf 1253401) (lf 1105925) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 102157552558725185994768402) (lf 2039929)) (node (node (lf 106113677910173) (lf 15435874311) (lf 106113677910173) (lf 106113677910173)) (lf 11732412989545260630046) (lf 6107603021) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 109963377180726) (lf 31339370061861) (lf 31339370061861)) (lf 127007486173379) (lf 1062977070777794724)) (node (node (lf 46730922074131) (lf 3424615) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (lf 7449731143) (lf 132507057823949)) (node (node (lf 972861642219094152) (lf 1572997) (lf 972861642219094152) (lf 972861642219094152)) (lf 12752183446) (lf 52232641372183) (lf 25636487230)) (node (node (lf 2886000675) (lf 1187898) (lf 2886000675) (lf 2886000675)) (lf 141300197630113) (lf 1826911) (lf 3211553))) (node (node (node (lf 630829) (lf 3342667) (lf 630829) (lf 630829)) (node (lf 1044928033423917192) (lf 15301640250) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 114912455614661) (lf 130857387475110)) (node (node (lf 99516339658901) (lf 3506545) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 11511308765289750265880) (lf 119311441764505) (lf 3227907)) (node (node (lf 55528894341157) (lf 16643981329) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 123710025162959) (lf 3457321)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (lf 125907840311491) (lf 1013431976446263456)) (node (node (lf 1433735) (lf 3391835) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 126457259802696) (lf 7315365933) (lf 7315365933)) (lf 113813212455107) (lf 136904835670185)) (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286629) (lf 8855378520966094717072) (lf 132507057660081)) (node (node (lf 10805829783) (lf 13422362631) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 9150562459341049888920) (lf 3260685))) (node (node (node (lf 1351813) (lf 3309885) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 109963242962996) (lf 127005338427555) (lf 127005338427555)) (lf 56630687883331) (lf 1603340847750594596)) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 131955757547606) (lf 4228243499) (lf 4228243499)) (lf 15906480331) (lf 68727060930637)) (node (node (lf 31338296188951) (lf 1089553) (lf 31338296188951) (lf 31338296188951)) (lf 31339772698647) (lf 46734814781461) (lf 25233924152)) (node (node (lf 106113677893785) (lf 16643981319) (lf 106113677893785) (lf 106113677893785)) (lf 105565935550622) (lf 8389353501) (lf 3277079))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920688686960707141640) (lf 123157516910646) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 7584211047)) (node (node (lf 50031738724379) (lf 14228168788) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 1540282755446259734) (lf 141303956250849)) (node (node (lf 87650737709102135901454371) (lf 14227767313) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9445602264933595480224) (lf 53332690001999) (lf 3391779))) (node (node (node (lf 1679533) (lf 3293521) (lf 1679533) (lf 1679533)) (node (lf 32438747488291) (lf 1015866) (lf 32438747488291) (lf 32438747488291)) (lf 119311039013063) (lf 128108608659625)) (node (node (lf 6641530511650192507012) (lf 3473779) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320592) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 499741) (lf 1089660) (lf 499741) (lf 499741)) (lf 34638576050203) (lf 136903762043081) (lf 3293443)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 42336097181763) (lf 123160269275294) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 116559507521576) (lf 56628540137507) (lf 56628540137507)) (lf 125908377215173) (lf 1153045214162190496)) (node (node (lf 1695919) (lf 3244381) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 117661971955796) (lf 11879686309) (lf 11879686309)) (lf 113263389532354) (lf 9150666052579047833768)) (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608782356) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 12819095703) (lf 14362001415) (lf 12819095703) (lf 12819095703)) (lf 105565801250972) (lf 6107586587) (lf 3211535))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 123157382692916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98531217821735768159698950) (lf 130307766132933)) (node (node (lf 1812127763) (lf 3228003) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 15301640282) (lf 7449600047) (lf 7449600047)) (lf 1062963875027697860) (lf 13429734148748914294828)) (node (node (lf 10330428896601853558792) (lf 11275378728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34638307581975) (lf 14497259668) (lf 17181909224)) (node (node (lf 7084274890716363292816) (lf 10200743953) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421857) (lf 8389402701) (lf 3473689))) (node (node (node (lf 237585) (lf 3408201) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 136351656640566) (lf 97318121824421) (lf 97318121824421)) (lf 44535120453641) (lf 1612349146650951718)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11215841098488869093392) (lf 15436054630) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14966972619) (lf 7584210991)) (node (node (lf 10404368998033204142098) (lf 1089626) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 122060287959238) (lf 141303889133792)) (node (node (lf 93469629776035) (lf 737297) (lf 93469629776035) (lf 93469629776035)) (lf 4765294659) (lf 52232909938767) (lf 3309861))) (node (node (node (lf 647185) (lf 3391829) (lf 647185) (lf 647185)) (node (lf 11611234467) (lf 1572954) (lf 11611234467) (lf 11611234467)) (lf 114912455598217) (lf 136904835915977)) (node (node (lf 30238247673875) (lf 3375481) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 101553901283135817486237712) (lf 1657386792662171728)) (node (node (lf 12684861589) (lf 10200743943) (lf 12684861589) (lf 12684861589)) (lf 11584834533905444192282) (lf 136904298930389) (lf 3449251)) (node (node (lf 99517413531813) (lf 12886147096) (lf 99517413531813) (lf 99517413531813)) (lf 55531042021443) (lf 6510338081) (lf 3178801))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926090784102505085681668) (lf 123710025179297)) (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 16644571256) (lf 4094009387) (lf 4094009387)) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 47832446984211) (lf 3506553) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 132505178595529) (lf 141303419363565)) (node (node (lf 6375612447) (lf 12080701492) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 136904298930377) (lf 3178761))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 126455112319016) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 6913024035)) (node (node (lf 401425) (lf 3277151) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 663629) (lf 1941675)) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12617949348) (lf 5839151123) (lf 811059)) (node (node (lf 53328528793625) (lf 15033491552) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 6510305357) (lf 3178773))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 12080611380) (lf 22542605918217) (lf 22542605918217)) (lf 127007486189767) (lf 129757943210148)) (node (node (lf 84672462880915) (lf 3457381) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 16175177901)) (node (node (lf 720660063086346376) (lf 475141) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579116744491030) (lf 52232641470535) (lf 208915598770236)) (node (node (lf 2885984291) (lf 12214255633) (lf 2885984291) (lf 2885984291)) (lf 106115557105825) (lf 12839492374438240419868) (lf 3244315))) (node (node (node (lf 630789) (lf 3162443) (lf 630789) (lf 630789)) (node (lf 128104984289445) (lf 14362001466) (lf 128104984289445) (lf 128104984289445)) (lf 1477220814650114056) (lf 130857454854310)) (node (node (lf 99516339626131) (lf 3441009) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 8781650092566125297862) (lf 16175194319)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 123709622509781) (lf 3187075)) (node (node (lf 29140078370853) (lf 15435874321) (lf 29140078370853) (lf 29140078370853)) (lf 6644359235) (lf 6376054863) (lf 3375401)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 141302345441489)) (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 13422510152) (lf 7315267629) (lf 7315267629)) (lf 50033081278531) (lf 136905372803273)) (node (node (lf 84023517546404981246148614) (lf 3375485) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339638579221) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 4228112407) (lf 1105978) (lf 4228112407) (lf 4228112407)) (lf 11658617006051033448476) (lf 9150593986187843240136) (lf 3178765))) (node (node (node (lf 565253) (lf 3178813) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 100067638165556) (lf 127005338443943) (lf 127005338443943)) (lf 47834058006599) (lf 55531981545509)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 123159664394326) (lf 4228259887) (lf 4228259887)) (lf 893005) (lf 68727060930661)) (node (node (lf 13745439023113) (lf 1089543) (lf 13745439023113) (lf 13745439023113)) (lf 103366241058964) (lf 1744981) (lf 3080313)) (node (node (lf 106113677910169) (lf 15436144742) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 8389353557) (lf 3162391))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 116560447045686) (lf 26940786647049) (lf 26940786647049)) (lf 127008023044291) (lf 1892455)) (node (node (lf 29139004465171) (lf 3457383) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 15033401440) (lf 16040452263) (lf 16040452263)) (lf 7449862223) (lf 132507057823917)) (node (node (lf 972865490711134344) (lf 13422362629) (lf 972865490711134344) (lf 972865490711134344)) (lf 12282282134) (lf 1540282755446358086) (lf 25636356158)) (node (node (lf 3422871587) (lf 1572881) (lf 3422871587) (lf 3422871587)) (lf 869299194305052832) (lf 53332690034775) (lf 3244321))) (node (node (node (lf 9887797121271134814212) (lf 3457359) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044931881915957384) (lf 15435874362) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 119310502125765) (lf 132506789404901)) (node (node (lf 117108525703317) (lf 3359091) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 62127843434569) (lf 16040911055)) (node (node (lf 270365) (lf 16643981317) (lf 270365) (lf 270365)) (lf 34638710399019) (lf 123709622509769) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 16644186232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13624729795) (lf 123710025162911) (lf 3506473)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 11274764328) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 1153045214564909216)) (node (node (lf 1695879) (lf 3440987) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 131954818023496) (lf 11879686315) (lf 11879686315)) (lf 13893214411) (lf 9150666052579048063176)) (node (node (lf 118207768879251) (lf 3473789) (lf 118207768879251) (lf 118207768879251)) (lf 31339638464533) (lf 8855446076609906966672) (lf 132506789224625)) (node (node (lf 12819112095) (lf 13422878792) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 9150593986187843141784) (lf 3293453))) (node (node (node (lf 1613957) (lf 3211583) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 116560312827956) (lf 127005875298467) (lf 127005875298467)) (lf 56630687948871) (lf 1603336999258325028)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 136353804124246) (lf 7449468971) (lf 7449468971)) (lf 14027432133) (lf 68727060930605)) (node (node (lf 31337759301641) (lf 10200743941) (lf 31337759301641) (lf 31337759301641)) (lf 34638307680295) (lf 5704818709) (lf 25233924152)) (node (node (lf 123705863938201) (lf 16644104312) (lf 123705863938201) (lf 123705863938201)) (lf 105565935485086) (lf 6510256205) (lf 3375385))) (node (node (node (lf 6198790635083801870468) (lf 3260743) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724715757726105608) (lf 125356540198966) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8486466157489704943750) (lf 1612349146651181126)) (node (node (lf 46732801187861) (lf 3244397) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688749) (lf 15301836900) (lf 62125695688749) (lf 62125695688749)) (lf 14966989007) (lf 62129856897103)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 12617996332616565440534) (lf 141303956250817)) (node (node (lf 11208532131) (lf 14228267092) (lf 11208532131) (lf 11208532131)) (lf 1153027620231053472) (lf 6510338135) (lf 3178789))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 13423345736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107132035271) (lf 136905372803303)) (node (node (lf 7822122132367603810436) (lf 3506547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827363070096) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 12684861595) (lf 139271) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 119311441666201) (lf 3326211)) (node (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692867) (lf 122609909481630) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3211577) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 927837191354318982) (lf 3277149) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 14227816532) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 9150666052578913616040)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 11363446580124630417428) (lf 5704933443) (lf 9445818464107209818288)) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (lf 103915929829532) (lf 6107521051) (lf 3244303))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 125356405981236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 113812943986883) (lf 130307766132901)) (node (node (lf 5570224147) (lf 3309923) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 15435874394) (lf 11879702699) (lf 11879702699)) (lf 1695823) (lf 13429788193594314162220)) (node (node (lf 10330428900450345598984) (lf 12080021509) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666835947558) (lf 118761551593620) (lf 17181909208)) (node (node (lf 8264866511433774596240) (lf 10201735192) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744829) (lf 8389402653) (lf 3490073))) (node (node (node (lf 368657) (lf 3424585) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 12214829110) (lf 92919941079177) (lf 92919941079177)) (lf 44535120437257) (lf 131407277777095)) (node (node (lf 83418980840616371656237060) (lf 3309935) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124826914795126800) (lf 136355548954736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040714443) (lf 7449927759)) (node (node (lf 87421711769747) (lf 15033171973) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 122060287959190) (lf 141303889133760)) (node (node (lf 1351717) (lf 1187930) (lf 1351717) (lf 1351717)) (lf 5570601027) (lf 6376087639) (lf 3162407))) (node (node (node (lf 253959) (lf 3424597) (lf 253959) (lf 253959)) (node (lf 11745452195) (lf 15033958496) (lf 11745452195) (lf 11745452195)) (lf 128106595131529) (lf 136904835915945)) (node (node (lf 47830433718291) (lf 3408249) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 101553901350691461298487312) (lf 1657386792662171696)) (node (node (lf 846764701413228692) (lf 10201653272) (lf 846764701413228692) (lf 846764701413228692)) (lf 1548349) (lf 123709622493337) (lf 3482023)) (node (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (lf 46734412161093) (lf 6510223393) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p2470577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f9e338874097cb17343a74be3805a00a4408878517a92f86017802d005600a412b87e70fd21e143bd8811119221f419f87270e52196c29c842712a615ac2b04ba58aea1cea5a2cb4512ce19fc5d24bb3960220125a2cbd11766257c19f88150efa248c5a24bb38ae22eca5edc8c30cb21dec4654bb38e821a54345894f12c6187c5d94bd3800a04d40c480fb000224ac5e9894302221ecc3b7879f17862f6c4b34bdf8ba61d3a5eec5cd0abd2f6e5eb8bd984620d3a5ebc93b005a00a45abcb5704ad2e165c287ec97ab1f9c12b4bc3926224ac39988fd0f0a24743a7874d099e2f0a5e9cbcf17a30c044a34bcf867e2f365bd881097970bbc1ec4bc98da6199a002c005020a250c5e3c20f178b03ec1a74bc38dc2022a407c783101d2f06177826e977f2ed443e4bb98f0a24743a64bb58ef62d5647f8732872720bc3994005841e03ec0028b5486771cd447f8913100e0c7a002c957000a24ec09a818901f60cec19e839312de2e9434a868b0d2219fc4a7896312d6259c30f8bb9176a257a5dec53917771e044414bb9805e00b401484f9176f11ac42e877b118618da5dac571176700bc01680290c6e230c3bd885d08ce109c2b04bb18c6e2ebe29c8bad918e23ac4404bab8a720c7c5d4c883174f22dc4064ba58e822e8e2b8856b1743257c5cfc953173b16e44b94b9b90ba2e66489887c972f1dcc42d4b919636202a5a6c20104d52d2e3a6882f91fa1dce48f891c8727251c4ab893b041e00b40158773072620bc4b3873511fa23fc3c2877b104e201c1bb831f06fe24fc5a58b3d12c52d2e30f8b90967b0804193482f805e00a45a5894f0e6a24143bf886108ce109c33543939276083c0328063126200b4015800112562cf45a68967043e022c3cd879d0ece1dac3e5882f0f8a06ac0ae873511fa23fc3c2877b104e201c1bb831f0b520e4a5cac6af12c52d36017802b005219d45a5867b12c6253c4b58b910e6a1c9447f89050ef61dfc43e88610a72119c2358953084e13e45a6856097272cdc47e4b91805e00b431b8b8f964a1cd25c6c9011707240c4734773856601940318931000600045c187670f9606ac5b3877302b92d9e2d48972967b2d9c59e8966971710c432b4b3d805e00b439a88ff120a1dec3bf88c310c22cf44a7868d12c62e2630f8636970701940018b8296cf2d2c5b3894e970f21845c2c8eb12092e0e3f982788fc723ec3f14b818dca199a002c20f01f600140828b5496ff0ddc5bec785104d2dee3c288fd0e692dd62a784cd0e95001607d800516ea250a5bcc2fb16ef00b4015831e96eb083c1a74b73870a25ca5b4c449169d2d5e5ab87ec96bb1a145a3c41d09192156233827796d61fba002c95704ee083c09a818906760cf410c821512ce2d7442a896f1676253c0318931005e00a4002892b168e2cf442d8785104e24745b48377128d2da616a81a506fe252c5b483d896e319c439d4b698eae25ac36d874c90ab03ec0c48135041e085410c896712ae2d2c4a78b69126200bc01480051256022c3cf876f10aa1cdc21e8b6f920e2db62338b6b8f02218a5b4c13516cf2cf44308b578efe241439a4b4b805e00b40158b57089223fc5a7877b12a621f446185390e4a18dc5a54b65886e153c267865696c7222c481892296c31d5c39e4b5f889219aa5aec95712ce24c4017802d00520014495825b0fda1fbc3bf8781120a218c5ab894f167a119c045843d16b71e7c5acc8fb10a92d5e59d85d084ef083c07d827716ab0d3c4a1437581160dd43ce4b53929e2d0e21984668ff3107432545dd8a46177421b854e8ba31cd44b743758ed61fd413c427780c6062400082b304ee1fe40ae8375041e04d407d8931005e00ac01480051256041410c895712ce2d0c4b785d101161e7c3b788550e6e10f447f89050ef61dfc43e886108ce253c2248b4f12a62d4628e8538969f15a42b045d1820a255c10c8967026a03ec39b88fd120a1e143bf891d10c22cf44a784490ba21d3a5a6c56712bd2d2e4b186730cd517462e685d10ac615bc4af4b498e6a2c8e59188069687255c4b3827706ea018c498802f005200144958b3b129e2d0c5a3c08b0f361e7c3b3876f0f96215421e846710b61e1448e81ab168b17f43a74b4380ca018c4988003167a216c3c2891d04f21fcc3b387cb035617443a74b3d805e00a459e4b418a3a254a3fcc2b300ca000c3b9c7c90ee61fe413c4b3f8eaa1cea59ec467098211aa59dc4490cfa19aa13bc06500c6000c000815b04ee1f2446e87f896730bec1c2831a966f247c4644b35880618da599c61f0c692cc62c5873e965f15ac2af4b2d8c92191c25d86cf00ed2cae324864709761082594c4e305a2027a593c91f0fcd2c964618b23922623fa590c109020e2be2467c8eb119d2c7e0ef864a963b0ff43194b1b8efe231a58cc10506812c5e10c833e962b1dec403831c96271da40084b118f0a221c2a74b05802207b45824b0f8aee1582586c90d0f992c2e3ce8b0980de1e463b587908ecb1d940084b0780222c16037876512161e3a581c8fd1603247c4084aff8f36242c4384afd87461d3257dc4490ab92be610e821f15ef00440458769121a1e7257ac79d01152bce3be891495e323bc48f88fc95df08b404f80ab015a2bb60a789be95d704742b04ae9846219aa573c1f506552b9652583591465) (q (ReplayFast.packedGroup 6 0x316c2198b6d11a1001607d8005066a04144a187b7025a31444a58c530f0a232448e87c5127e0d8449d8c5f8e7a2fd434a86910d16259c4a7896b12c610cc62ec6d510ab187c32b47c5831203ec1a7834d0e7e083c1d7873d18b624ec62e89670cfa253c0c4802f005a00a43a787c50a9a215412a4c5d9276083c016802916a6218c3c087ef0f8a095262dc20f04621a543458967129e258c62cc43318af187c32d4c53825a216c62a893f06c224ec629873c98ab230442d87e7005e00b4014834f069a1cfc10783af0e7a314c49d825516a6259c33e86710cee253c4b1896b08d61bec31d4b53925a00bc01480270c9e08f400f81d7064e0cac1cb80f70b022d4a629c02f00522fd434a8b5312cd3146017802d12961d643ab895f12e625ac2eb874f123a1e1445688c10c0213e42dc894f12a616043a0868912c61abc31d4c4d980e254a601c61f0daa19623dbc029005605043de877f0fda21843db8785123a31346014c4f8462199a601c02f005a00a41a7820f0e7a301412b8c03129d31364a5875912be30fe2eb874e8f8b018c498800112561d3c3a685e70bbe0ac45f9476f97a21fa219ac005031203ec000892b066a0cc408887b30ede1e7c3e28c45126624b4498892b187e0d9c49d894b069e08c4116834d12ce0ec404f84bf01161b84625c74d18932474623c78511fa1cba622c3a1188703ec1a64c418892199261fc02b005230ca61ec3a1069930ee3b988ac987300b4015802902820c8c5b3c8110f711f164b78063031200044958335066204443d8876b0f8a05744ab8b670e7e15c42b5895f0b4a254a604c2cd013d2fde3be88b096cf252c3ac8b6712bd174633b873a866b255c0028189005600a44a1894b066a0ccc19e85d118122fda61bc7bf186b1e044838732984b176430084c5898a1d2a604c02f005a00ac01481410f7a1dfc3f688610e7a301412b894f127611ac348873f12d615c427c895e980b00b401486951811174601580290ba22fde619896e9023244c403479d87261d2a2e8c063126200ac014800112561d644af83a90746056c3e2876b0f3a022c2ec8bf7123a1e143db8140866b00140c480fb005600a46028811066a05043db87bd0f7e1e143bf8781123a218448385d0967700bc0148c2508d613e44b545d1967617425dbcb5112b52cee59d894f005e00a461b874f12be17342b88563084e119a59dc575167520466028005005e00b4014881106b60d7c49d896f0e7a1cfc5fa86950d161a442b88967129e258c4b5895f09f2187c5db4bd19226230a408c02b005205043db878510222f4419f4c05800a06240158029180a0cd40a087b70f7e1e143c0891d120e30d44af8c3780c624c4000892b0e9e1d342ec85d305762fca61ac7590ba1301600280fb180930ce39981411863241c616c8b70f7d3016602835b06be24ec4b7875912be25cc6168c2f8b72254a616c02f005215ac59787410ac2173434a84270e9e253c5b68926980b00bc015802902821edc3dc87bf0f0a1dec3c08811123a21f44838c0496971cc436a8b4a98571a3c39d4c27883214ea59dc73b041e2cec6134c298efa24023e1c90b0f85309633b8691184a259a613c9670d2a309610c893a984708644b34c218d2a1d0260fc74f099e1d32602c74f067e1ccc2e6872912de14e4597895297e7022c0ae879d00cb24343e24005831203ec09a800500ca04144a58943180a257c5f983a10bae305c4b789730e9e24743c287e7100a216c43d88c118363076017802d0052301c39f89530b02095c4a7893b08ce10cc5fa89669837251c3ab83bf12d600b40148b39127e0d3c1938c09005a08c4100896712c61abc599427784ee11aa60cc69112d5305e2eb8c10982b105c609c49507e130164a5894300c624c400085f903561f2c3b387c302ba2fcc2ef8c1312de1d646024c1387423046399882f0e9d303e36d874a981b0bbc1eb425184a224ea605c57d0e7d302612b893a980f00bc0158bfc980b00bc016802b00520d3c39f857d0b0e254c4a7851b0a7221f43bd87e910ba095c601c467127610cc118896698030804346864697ff2414467865897fb146c29c4bfb8efe1fb25fcc4130a752fde3ab874b0db625aa5fac67f0e79019603283a101f62fb45f9c34d12852fc62e6874a97df113c2b24bed8746251a5f1c91312212f4e2b88b458eb21cea032c95717a625bc0028135031203ec031800112562d144a181110f5e1ec43d987670ed61dbc3e587fd0f8a1e7c0ad806502b92c9e2b5874080cb018c4988be3127601944b3894b0356174c499892d126200b4014892b069e0d3411c83b1013e12fc228808b0ac215ac4a98b5110f621f43c2877b123a1fa43a982b104a1019649d812d00ca24c4016802b0052193c593895f0ba6252c5f6893f05f60c7c40288070f0a1dec48e87e90ea6094436a86e105bd2fb64968027069e0d34166823d003e075c193832b072e0efc07b8be18ad61cfa593c571005a00a439f8be104ae2c9c48e4be397c62fae5ec896697c7018c498894b0356174c499892d126224ac1a7834d045a0ec404f84bf01161b843a9891d0f0a21ec5a88953165e15ac270856096a300bc0158b5097c31d543a686d512d52d165a2893b17c2259c5f1833f0e4e1ca4017802d005600a412b87e90ef621f446185390c6e254c4b18be98ad6) (ReplayFast.packedGroup 6 0x23ac4304c7d800231ec4ab88c701f6209c49f8359128631f44a78beb97d632166408b4298fb231c000882718fa24fa63dcc8518f624fa642c0fb000a24dc2b68561084e0004017802918fe253c641c467190321843bf89050e5d31fe463800118fb0d644a1894b000a24dc07d8055029e0f141a64c7b800a24dc63cc56d0fe131c62f684450ac5319649d835d06c6250c49f894b069a03c41df832898c706ec4a54aef92860ebc5778350985f1bac33248c78002231c631893e97db318c0004bd7841e19b25dfcbbf180d2f5611b834e918f231c0008005126e2f5439988fd11fe24143c2877b0efe247443e8861180e254c2bf858312be253c5a1896717ae2fb44a14bd7800203ec1a7820f04622f5a611c3a3187d2fb65f68c3e968700bc0148b4297ab001449b8957174315cc2b68ba0973f2e6447f48c780021ccc47f877b10fa209c451cbb712a5209e00289370fe303c429e4473800a24dc07d8933125a009c078814d0a7e1584239805a8f6f083c333436b883a14fa000c96f185e25bc000802f005a00ac0148bd512961d643ab895f12e625ac4a382fb070a0c84403880b0ef61dfc42e88c718463192087c773121d018e2bc8740800324fc031896f000a24dc07d8933125a009c5ea87390002252c3ac87570fe2257c4b589430bae0d341a788270f6e0f1402d814e800325bc031893f17aa0014000892b12961fc4087836b0f5e242c40e47f18eae25ac3ac895f0e72001449b80fb126624b4013833311462e7c33e8c230fe2259a611c6890cfa2c325eac005126e2f543a0406392de018c6174bdb8af21cfa031c96f17b631c4031893f000a24dc4a5875712e625ac61185d7005e00b40148741104e253c27c846b10ba251c3bd88071671209e344867d12c6209c4b34c7792261fa25edcbdb12dd31d62eb8c3f18d72d8c2a74c559206222a031c063185f1cfc002893717ab16142c58ba09677247c443406392962f6c002893701f624cc49680270eb2257c4b985d718461d045ea8943167624ec0318b9f80b605340788b9e9847161461740638cfa308c0314b3b8d1619fc610896312ce253c6288bd116752f6e4ab8005126e15e463548a38d1619fc451896312ce0cf430f86d517b63142602cb371181018e344867d00c63012586cb0d12cd228e345867f12c6259c62887f18daa231c3a6877f12491dbe0d2814e80c7259c3b78962800b03ec002896f0fe204144a1806306ce0d9449d88a3127d2c36628896291470d3c1a682310742315241cc08b075a1e8446e883890630804343864680c71fc40828943000a25bc08180fb00c51efe486883084a32c3444d4063805600a439989070f021efc0a08733120a1dfc3f688fd0f0a24740318931005a00a4495834d07420d3c3a7874d187e083c2f381ab0f961d9c3cd88a30116259c158823104a131be21986568fe300144b787f106ca318e5da880718bf2de44a34bc3805a00ac17c833a8fe300144b787f1128603ec49f834d069e0e845e18367127608c462ac9670e5e23f447f87850ef62474461874d18a21b544b1896b18a708043438c1d8d86191a5e1c00512de1fc44a180fb069a0e840318931005600a4000892b0e6623f448387850f0224743df874f02820644637811103561ebc48587ca898b130c26248a3987a2f0a3f8c029005600144b7835f12ae03ec0808c370282018c498873311fa23fc3c2877b123a21f45f6874d0e9e133c637895f03561f2c3b388a30bd62d444a985670fe12e8e17183ce8fcf00bc0148c628f4b0bbc1e74779915604d604587790f49001607d8ba3020a250c00281350fce252c62987850e7e247460d895f0b0e253c2be8953069a0e840178029180e21f43bd885d18e5306e1a68bab874230fa5a9c38506f12bce27c86008fcf1f9c1a683a112961d643ab895f12e625ac2eb8c3f123a1e14456860109f216e44a7858112a51f9e3a087e7127e0d844a5893b0eb21d5c33f868b12be25ac4b389630bae209e36a8c5115e61d2a3f3c741125a00bc014834d069e0e8416687b712961d643ab83bf12be25ac1938c3f03ae247411e87850cfa216c63247b7805e00a4610867f129e1edc4b3400581f62e8c0828943000a306c3f38827127d218e28d8baa904f251c17d802d00560c7c4028807101a1e143bd8781104e1fa442e8883183a083c1a883a116e60de23f3cba3020a250c07d8c1b0e7e252c39e8029025a00b41a6834f18aa0e841d7820f0f0a232462f893b04ae1fbc3c0886316a6259c33e894f005e00a43f387ef0f0a1e0448e886318e71d3c2a684669837306c638c95f0eb2252a60dc943129625cc1a6834f0742083c61f891d0f0a1f9c40288c118352f560168029069a0d3c1d083bf041e1d3c193891d04c21e145ea893a973b2e744af4ba392ae2e8c6354c198e5214e259dc85d0fd200bc01680291676095c235893b09f23062637c5d312b531ae635873e98db0fac22a4c6b929625cc3ac895f0b52256a634c6890e81319e17c831e98cb253c631c4f908d51dbe3b78c5098c31b3403b47f18abe173460847838f061fc262dc6df0e951fae48187ea95e71dcc4604335975e2cd2002c0fb066a04144a1800512de30f45794c51805e00b45c44b6d883a1912579c72f11fa1e1448e874f0bbe256a002c335020a250c07d8c3d00091f1657988088f6f))) (q (ReplayFast.packedGroup 6 0x33a647588e899cf1a145b64ba7840219d4324488391062e9c18e4ce58daa10cc671cc6b0e95329e653834099c31a143914cdf867a19723cfc79f01153376219855299b719bc3224cd987c6124266bc08b0f4223743e881a899ab1b4c38f48b5916e22d2669c0fb0aa933462918c9c999f1ab43234bb5976a2442666c091011a17da665c74f07462732664c6fd123b2474663c91f11c53316078815099871b54660cc490e9532fe0648cbe968704745a14cbf87e614fa65ec1eb166532ee369874a8487090c37f4b5b96b6022a65cc9010e5d32de2ba8740996b035418f4cb384321962658c33f195f248c40ac903102932b649188cd92062332655c1eb06362e4459a4ca9823a053a653c88f116e20625fbc889122623c2480cbf7120132960f58322994707ac5c44ca186ce1cd264fcb3b11f932760828550986b30d44474785829e1e1407d88870aa12ece5d983409937069c3004b47968e18d264ccb250c692bc63958af10e69325e11b866c992b08dc3354c938bae1d2a648c4f90df9323e27c8704991b10043194c8587f210ac2334c838a4a1d9263bc2190cb531ce28f8521160d3196064832a97070dfc1934b1397061eea3b4c90d0ed11dae3b583fd16252c2e585808a98c704142a94c4d81a60c725fec0d517f930be34086648f1f1e3c0374c1b86ca1cca5f6c4030c651d9e5d786328ecb1d9c3b24beb87420dfc1ea4bc38866153a46fc0d50639219e04586e30f4622a446f439b9216219a1ccc39b00e20e625dfc1d706552ede30f86e515b52eae118826e974312e425b8644973b1bb411a8666929f114461748c7918e2a442b88a8c918f15d42c38aae91470d84430c04d02811e0617c82fb14911dfe2af84750ac91df60ca819d07a911ce0dd814e879b03ec000877d1276231c1ae8943069a0e842398957005e00a41e6894f0f0223f448287850efe24744308c72879b03ec4a580010efa24ec463835d128624cc496834d075e0ec404f83a108e6255c1e68005126e1e0447e8785123a1d3c5d585cd12be06ec282887d8b12186a3c0c72f00011dee223866488e70004239894f0e5e001449b80fb005e00a447f89050ef61dfc43e886108ce109c5a188a288e7000400289370aee11cc4a9894b0efa24ec07d8933125a1e041ae8943069a0ec41d783a1176e027c43d84450f0a158c48e8be48f0300143c0893688e71df449d800108e624fc1b18bec900f31dc40344738efa11ca5a1c56d0ac1230e2f686128fdb1b94332478181f615dc3c089670fcf11242b047818efa24ec00080fb005a00a43c08731128624143bf834f0fda083c12b478180021df449d802d005208645ab477d81f62d0c00087e7127e0d644a1877d129e1e045f589568fcf1df44a7878112ae0f343f3894a904f03c42bf814a8fcf00040028937005e00b40148c850e5e259c47f89050ef61dfc43e88c310c2301c235895309d203c43f38826968700045a1893f1786250c000877d129e1e044ab80fb17d52d0e3be894f00021e044ab83cd000a24dc017802d0052252c5df895301e21cd447f89050ef61dfc4618861168611ac4b384e9173a1f9e2bf895f0fce25ac177867b0e462bbc6464b9d80021cdc47f877b10fa209c6264aef84020caa3c0c005126e2e843be800101f6320a3becb9d127e00045778957000a24dc3be858312a6301c4418781101a03ec2c4895f18be0d644a1887b0f0a247460d477d973a24fc5778957000a24dc02a80fb029e1df44a98c0710f6220c3c28781123a20344a581bb000203ec4af8c5f06b2306c4a1477d800a24dc02a80fb029e318c000877d0d1a1a044b1896718a22d1e592872e8efb03ec5ce893f000a24dc02a814d01ca00045f6835912862d1c207877d09112d1e496802719211df60008aef12ae257c002893700aa03ec0a7894b035e06946478c6512ce1cbc47f89010ef61df446188b118a218044b184e9168d324663f8024991f24cc4968447013e08bc13782c50ccd2bbe5ce893f000a24dc02a800101f624cc4968577029e15842af84450332027c4a58aef19170d645e14b9d8002001449b8b9d12ae322c2c18c7a991b1ab431d8962991700045ce8957000a24dc02a80fb029a03c463dcc8d12a531960dd85d712bd2e76002893701f601542bb814d01e2254c0008c8b10fa2eda5b9c22704d90f360008005126e03ec499892d004e231c6328953079a24ec1ae894312960d341e28c8d12ae2dcc02d8b9d029d2dce499892d118e00041e6893b06ba250c4a580fb069a0ebc1d8809f000a24dc2bb84450ac10f366328953000a24dc07d83cd127e251c5b9895718f62e742b04c7f84520d3a63dc00118ca254c1e6893f128e2dcc4ab8c7f18f52dce17d802d0056301c4418781101a2dcc1904c7f800a24dc1e6893f0aee31fa1e6c00118ca254c1e68957191b301c43e8c8b8ef6322647f872e879b31944a98005126e0f345cec57317390f3600080fb079a320e2b08c7b929e109c64143cd800a24dc07d8055029e05340718561000a24dc02a8933125a009c2228441004a07d44a583cd035e09a4113809e98cb231c0008005126e03ec63d8c6498fb30a43974c7b800a24dc63e8583129e31ec4ab800101f632245f589429913000439788c70666001449b8c7d0afe257c63d895711fa1e1448e8c3e990700bc0148c82990f) (q (ReplayFast.packedGroup 6 0xc60188042807324bc01c4027804e20f201ac035052d027e15f80ae80b700c402d40578062015a02cc03100b101460518050809f028c02740538146014a028c03b00a1013e01d804e80a700ec029401d803a027a00dc01b013d006600c809e804b26cc0124903933e009247dc99b004923e64c9802491ef262c01248f593760092479c9a7004923c64db802491df265c01248eb930e009246ec97f004922fe4d78024917b26ac01248bb9306009245cc98f004922de4d18024915325ec0124095812a0092049c093004901260248024808f011c01240438086009201cc039004920f64968024812f025c0124045808a0092037c83d00dd004641e8010811722a4045477591521dd243ac8a910e91e36454878c8f2b23743ca477791ba1dda3b8c8dd0ee1215e46e88569097237442547d391f61f4a3b6c8fb0ed9208647d88208fb723ec3ed47b391f61eca3d5c8fb0f551e2e47d878a8c532434314489b921a226a434c90d10d11fd648687f48fb324343ec47a9921a1ea23eac90b0fa91fce48587f28fbf242c3ef47af92161eba437c90310dd225648988f083ab244c0ea489392262252414c9131051210e48f88428f43247c3d04799923e1e6241fc91f112520b641f882c8f8320fc3e0488f916e223a268c8eb09a10fa647583e88e5723e4395487991ee1caa437c8f30e55210e477872a908323d43954629917618a23eac8b90c511f4e45e86288f4722fc314452d90f214b2268c86f09a10fa642183e88f4321041f441d58faa07523ccc7d303a9022e3d1808a8f2b1e84045406f8f3201ba3c9c79300dd1dde3ca806e80231ddc00847758eea00423b8c77100211db63b68010980b187c6024b21807a2c8257cc03f15f131b630f8d2c821b00f408642df814e0b7a170c0a705c106a605281a8835702940d540db8056036a06ec02b01b90b7605382dc83e700b40f941ef805a07ba0f8c02d03e1044601e8110821700f40854223807e088a110c03f0441089601f82248873010421c443d808210f221dc041087510260178408880f00bc20344fb815213ea028c02900a1013e014804e81bf00ac06f44ff815213fa27ec0a909f9014e014805281b300ac06c4b298d1232da14bc2991ad902be05782968a33012463644578092115a229c04908a51156024845480b7010c02d451781621462289c0b10a251456058851681eb02c428a4033806603d207bc03301ed03e601980f885e702bc17942f1815e0bc217bc0af05ed06f605681bc80af010c02b4059808601620dfc0ad037d10860248b28824f01140934129808a04a211dc047047504ae022812a806f00dc21042f5815e0bd2106c0350419070605681c0847f011c11f423d808e08f2212c0370849108e01b8422841700d41054207806a081a104c0350411081601a82049b671a2c3a04297852e0bd26d8c6c90c8d36be02a814e9b5b11443364dab8c32184c0dd85949b5324743a64da789ca135c3904da58e3613643914da388b61bf26d0c0550915367e1ab8b18987730ec3004d939b261cca6cec05502a1366e1c98c929013240c4044d998bbe2a7a6cbc1ff0c8d365620883f09b27244447f4d918a462a72363c6c50d8e01da3cdc79b0115352e2198d4a881711a423583dd0815363e15e82bb067d36361d58d8b8bb61d3a6c4c0d3071a0c726c3c17306391e5e03788a90f2d36162ef8d838a46153a6c0cc290e6135fe63e88e69afb16a454f4d7b8e3612e43904d7989f233246494d7787a20f4c16a81a50e0a1804474c8e911d622ca6bacbe3111135ce30f8aa29ae3112461747698ed20042426c8a910991e4616e806f0f221ffa424c8fb1091211e48688469117240c44585509adf1b4c3a48555084e19a26b6c1d9041535ae3698d69884e19926b3c91d0dfd35960828a009ac7077c107826a9ac32d8c64e4d5f821e1d1a488c91312221d1a6aec58d0e81356e10e86270cb135662858614974b1a545d24aff95fe022a6abc5d3198135560d286009aa72e4c3974d4b9a96195a6a8c68b0e79331e1bf87469193331c4644d4f89360fc26a6c523153d352e39285529a931d6c28887209a8f1bfc3a38d4597c623926a1c41b0c89318635687048d9f1b3c6304851921621426a0c6350c7618842034d3f84620d2a69ec30107460de269dcafd14950ed611b835287670ed404c83b29a7310cc3978c9f0aa934de1d58d358bd21d3a699cb23063534c61df834a9a5f06841db4d2d8e622e4c32d4d2b86560c9c0be80f69a530ec408c834c96572cac01b86489a4f1a4439e48f191e21caa692c403151d348e0fb864697372e6c2334c09808e3022690cb670639347e4c9809e9a3b15ac29e4d1b83d6346c65e479b92161e6a68dcb91063534665618581151d301632b8c050c652fde3958bf70a9d345e01980370a81311e045810b0f4223743da4887988e221a68ac2fb06352eb65d6863690ff240c43f4d138a9a11a2462c90311891eee48187ba9a1334244924d118eae1742687c7570e7d343648a885f9206217a685c56915f5206e41f881a9a13233c32b4d078c3e1abc5f64d0583d60c7a681c4331a03153c32b8cff919e22325bdcb7b119133f662e8cad0e9d33ee656874a99f331f448a4cf78dca1c7267ac22b0ccd33ce35686aa99e30e841a54cef8ce2199a676c9031116153a675c9250e06) (ReplayFast.packedGroup 6 0x27c430084a700de22842e44e5b856e2fca72cce5506f1355e6ab8ace9caf189c57b4e55905a24a2729c73d0e96394633886831c9f2b2436a8aca9aaf355c7234e4d8b7616dc5844e4b86c6386617d8e189c930c7c29ac7250a6a18da723caab1c8b16945624e438daa2bf2639c1e103ce31ca3decc870f79390628f85210ec938fe5408671150538f608e814a9c6303544fa4d579aae2b3a6f2c5cd01f62cba6abcd57148d35de295876c9aaf355c6bb8a2d1c622b5c71281eb06c60bec39888ff1022241c45a8c2d11fa1dcc4828bfb0e9e0e841d383a5158a2a2471d89f113720d8c17d831b06fe2de4297856d0ad2284454d804d134e0b541ea81a5184a180457a879b1bc938ee4088e39863e38de064853c9c6b1afc03788da9c670f7421e4e3197c22b8a717c56b0e7538b64f389ad161538ae5e888110c6e32fc18f4d579aae2b3a714c56d1c4f04742af4d579aae38962e98ac49c2b14a444a4e13842e084c57b4e0f8ada14ea6abcacf1c2635dc52389b913e228b457183631aae2b747078a5f0e6223fc48288fd120e20446438773185a1d3c3a58c5b07420e9c1d286d50f362bd457086c319ce25cc4f88ac50c5614bc54d8e151c36284270ac84506c6013470a8de589e637926abcac50a5e355c1c989f313061d2c52f86d31512310433286671536109c228844f041e08e411b8e1d11d61cbc00c89051a522fec6438a11009a11a412c84f905aa1c845704d5792e627c44dc862b0cde19cc3988ae11536241447e890709f2321c3b988b50b5618046ab874f0dba1b6c1d3879b0f9621140d4804d1c29388e6858b69188213940cf85f49c4319243228e1f854a081270ecba10a25386e08e834c9c330e040f3831a9bcb1ea42d585ff161204fc0f38de49c2f096c12c81c5044938562d3840a9c272f846bbcd770945384658888fc9bfb2d8c3a54d779aee35b46fe8ac51572148c706ce0d0e79383e4c183a306aa08647044e0d8d0619c43448ae115ba382e6728a9a9c1332bc6964e0787460d02702c9210e95380e27184529c03327452d4dff8ce219926fec52f1aee18ac6b68ac5159e291c5718ab9145a148c17d83630e6623fc47e8811112a1dcc6f44dfb81de150a6fcc41707e137a61b18b790e9e0e941d3874b0e4a1ccc47e8907167622d42a785511bb201041f38651099a37a43cf81e10fa537de26a85129aef35dc56b4df185b21c0a6bbc4a30a5e35b46bb8ac5159e291c5718973157228b42918df303d637c26fac3a7074a2c2a6f9c3630e6537c647f88fd120e204459d8773116a153c2a88de90e9d35de6b68ab91aee2b126e6c6770e7935de2918acf1aee0e8452389b913e225cc51682fb03d630fc491880918aa21bc2a886210c4616ac2d38dcd1bda28426bbcd77148d37be0ac8b069aef28b46bb82fb0a4637bc44a89210e9d37be2d385ab03d6148c3108623137227c44b98c3f124637b44048c55142215446e6c36101fe373468a4ded8b0a1cfa6bbc1eb05f6148c396852f1aee210c43c889517ee22b4402888f124215440008de89bd71eac3c94de9831e376402083a50e9613343ca879b0f5a379617d85ab0b4e1e3c1c083211a2a02d41b080da9aef07ac17d861f0c42188c4dc89f112e62b74544873f0e7a244c2c286771536284457084f906c201346f288111a2a0c7c1bf8381019635dc3b283831bcf12bc3c74de58fd222bc12d860105aa06941eb4de389f211a26f0c0bd0b45377e33e873a96b701041d2874b099a2d6c21d4dd9815202943004dc78e7e1cf42c08a91086619dc56449df93be007400c801b015d131e17d889482b7371c0ad44a39bb22aaa008c4c70022124420084a30c7537761d28c469bb71ecc3cf4dd99ba62b126ebc9831bab22544904dd38b4a2b3a6e8c1a90eee1f42008c041098e10ec00888589b9f28ec2e78a389b9b0e045834dcb94d6372653285a514d1371e0328af49b8b28f46e1c5a51475370656385a5157936fe29185509b7b30942db8b0a9b7728641b18a329b731ccc6dbcdb706ba0d8c5174db794260d6450a4db5949e29542d28a529adb35b455d85df155d35b62e985d7155934b6180833e996f2b342d48ac29377135c270848a936f13dc2788b0a936703cc1cb8328935f04142aa49ab935628541b389f893570d7c1ae89f4934f0d9c026825a9347107c32542cb85960b3c0ee499f846a19b24cdc6790cc9265e27084dd07e1264e02480450ac1263e2708456930f261c530498b8746292a4c3ca4b13070e8c3a745f389f2013423445f18be6026c2f8497f833e04a24bdc419090925b6207848492d302ac02d4965945629cc522894115a925264a486af158e25862d48abc92bb28140828a5292b32ab42d48aae92a3252447d494d82460d324a4c747070a251651e85a9147524b600f892c92830e14357892f0f8a1d1a49ec049008e19b249cc61f0432225432d89358a960d0a481c1d9120524be0f58b38925b03ac48fc32b06520a8c10349138b02243633e87409217160463449038532081247dca6b11f316a453448f783d22cca012c96d004923d64ac890291e7255447d48f1929a23e2477c94511ed23ae4ba88f491bb258447948bf92e223c245ec95111dd22ee4a088ea917324e446e48b792d222fa454c965117920f649e88ba852f252445c40af92ba22da021c9351151)))) (q (q (ReplayFast.packedGroup 6 0x23f44148ced8ee60de42cd874e96232aec5a485af15421cf439f856b0b0235b45578a910a4633b45638941125e2b2c4028dc7162133b63388e531592248c2198cec96932b345a48acd176a0e1470c8acd1cc62aec1d283a713c2257c4d28951095e16d4584879715ea23642f186bd0db61e725d9c8291e0d2c566ab8ec50b7e16a44ad89a113ba3bfc3998ac3162a2014407877312363c043a74b158b5227744d0895b0b7e3c6417d83851a2a38640f08b15140a396c3a7892117c620a44a8837906ee12bc5d94b158b522c544878773187e2f6c5564b158b522c52762cf19074e0e9476b872d1d8a202c4078c87123625442df84af0b52256c4d089dd1bda281439f856b1a322ab4026880716123c5a762cf191dae16a47624f1f97c22672762c9a113ba3b846f68ec514093b5e2d48d81958627744ad8b491b023b5a78ec5b9153d3c6e55286d5154d3c662dc8d7c8313062405e815c9e2f2bd478ac4ed085e11a2789c18f030a04fa2eac1930baa2bd2788c18b1d993c1e05b837b199f0ad413c4bf393c2257c4d282fb070a3c1c5668f0f122a243c4048b7d0ee60c741bc874d0e9e307c0b280b7199e06345f94f0f85f60e143a384af16fe3c240b4817306f23c3618e880910553c2e17d83850e8e12bc4038f0902de05cc6c48b6702813c262e28777113d201e0f38e19051e201c12d4f07976a0e144f0895f05f61d1c4508f0582e63bb65a4831c914312bc2e288a11d9201ba690c01b107922fe00d88be987329747768a0e962b16fc17d83850e8e16f45bf8b150e9e248c4908927101220a445a8b771a2a0de41bb81e11bb22ece3cb8f04962b1cb417d83850bae30e45d98d21138e27642b58d1d1d2a032458a4bb380022ddc5d989429a43176c1c2874716fe16f42df82fb1e021ddc003803d13121f241a0815d102620a41bc4c398bfa175c2e682fb070a30e478380a313b238a468e8b2f137a032407d8d21027d3c1e2fe85d70bb617341c2874716fe16f42df82fb1e021ddc003803d007626743e48e2902ba25f41bc813f0f7620aa782cecd0ff63c12645cc8b12853c160428278987330e44ab8e29126d3c0e39989b49cb717642ed82fb070a3c0448a890f10122df43b9831d06f20ddc3a680cb1cb53c062ec85db05f60e143a385bd16fe2c243cb8af511b23c043a68923124220244148ecd06f13c0617d8385056e1b741bb86bd105620244974b7f85f62dfa6f5cdeb01b53bfe17d838511fe23f440888290ee616fc1bc874f0b7a176c7664efd838e0a1413c4efb899a3be62aa854f017e042a77bc0b50a4e1542773cb091dce2bd277ac6bb0d6e2a8c5538ef38d061cf276fc7951dbe1eb400580da9de3079c1904eef89da1802776c5cd0bae38a455b4ec5870a0bec4048d891a2a078470c8b77074a0e9c776890f16fa16f47624eed870a0bec4048d89125e386468a8b77074a0e9c3a385bd1d9a1e3c3cb879b11b21764776837b105a24a43a586db0d793bb64048b771b1216f43c787f31dd7078413c4ee995462a745948a8a9dcf176426285bd1ba21802772c02b0052001409e4ee3933237b44be4ee185f62ddc76b4edf9cde2bd276ec0a301521ccc47f89051022321c18e80c90a820fcc20e8edb88d6274a76cc80d185a04f2762cecd1d893b5e41585bd0b7e0e941d382fb070a345470c8ecd03c23b163cb8ec506f53b1e1d283a71d8d3b5620e853a9da7345470c8ed183c22c1a763c73311fe204470c8b0915ea17647634ecf882e14ea766c2fb1c320c743bb80b70f920572765c00b001e14b2763c92311621f347638af49d932d247254ec7898a06a43004ccf85f60e1436e86e1056e2b2c56483770cee20ac416880912363454497874703be333c5634ec58ff609e2761c2fb122a243c404886f16fa0de41bb81d304f201a40f3815d1d8303441904ebb85f60e1475f8c1f1246248440488291cee38641bc85c11d761f0c3c74ebf85f60e143ca879b0f923afc3a385c10b861e3c5bfce1905122dfc4024ebf85f62454487880916fa3aec1bc4ebd81ae0c8275dc2fb1cee0c74068815c9d73233c4204eb78c3e32aa5bac5e716e93ad6266854e9d67179c6358c5a9d631ccc757c36305f60e1447f8be3102220a43a38e4b1a2a39dc18e84af03c203443c787c30fe60574756c27906f53aae52186d514813aa620184669d4f19e46204ea58c3e2cd2751ce4d15e93a86144837a8ed73a7c4218637060e1daa74fc6230c421da274ec5d71cf53a6e25585389d33147c29087689c131a0c3388ae115ba1b5410c8e090e993a5e0ed82809bbb0e9c6ee4e95902624841a0874f17bb03ec5ee4e93823a1f9e2bb87e69d2308dc2288e749d0b100c29c4dbd9d0a06a46de4e8f8146029c12d4e8d85620aec1294e8b912a14e41f087a29d130f8444a4ddb8682363c6ed810c9d0f0fcc3254e859c9a1f32741c4030c753a0636a8a829cff2a0471f86830daa2a1273ec6ff0dfa0b644db4e7b8a36154273cc51b10dd39de17d838301ae0c72279c6d3134e0134158825715ea083c584866d080213cc21384649ceb007400c80469ce7013412c4e7197ae095a70fc6490c8a075c70f4e6f80ca1fd413c837b1cdb02dc0ae4e6b8d86399a734c04d08d5399e33786469ccb1ac427b86fc9cc707ac5a48d149cc307ac31d4e5f95c21b5456e4e5d92e6) (q (ReplayFast.packedGroup 6 0x3d3e3cb81eb1e73236435e4f2f9676216a77fc4271df13bc61d283a70a5e0e1417d84590b02244c4b389e71e461e6c634884715a207ac3578ef1122a243c462880916fa350431a832100da01ac3118e6e9de30e142df87470b7a1aec3c74ee19e4616f47384e09874a0e9c1b085bf070a22c448a8dd90e8e1e6c77085bd0d6e20343c78c2d1dc9092651682491c8d355628d854e99fb047c1a6490d86aa0d02427c58d12191ebe08e8579029d1dbe1f3843a89e313e43008f4b035109265448ac50ba613cc588875715c213c450885850f5e248c493880918aa22d41248969153613e43b78ab91ea61d0452f83a306aa382479c884e8edf148c2a8860101f61dba427ca1105f60c7c0648cfc84931ebc4928ce912462334462892109e62c4456284f1142216143ab8ae10ba60bec427891315ba242c56b81eb0c3e1b541248e2a909f2b141d083a314be386c489890b15722b746aa8ad68f5f13cc5888ac509e228443ab8ae10ba625cc4f889b90a5e260c3a78a5f0742386c55c85ab0f5d13c63ab8ae112e627c417d836109e2248c4048c4d1c32213c7a78a9a909f0bec2c0885f10121d5c7788ae089e30d843ab8ae10ba625cc4f889b90a5e1d3c3a583a7074a1b4c36d86d5026a3c8c56e884f12262a6c02684f90b4e39c44058bfb190e11a4278840a9ce30d846268e1916113556291861f10dd33f66aa8150908b18042d381a7834e2c2a278c42703d639c2124c973137214bc22c891312162b7456b861f19fa399460188950c6e0f741248213080e1c0c42284f110a21d9429384389de31d041b0853d0a7603241f9831f03d62b5c3448f55153534ee17d83811de12d264fe8f2f1a7513ce5a48cb709e5394e36186449b031da47914b4989e6360451183631692394a76bc5d3144136066c08363162a13ca6c0c39309e62c542798ed70ba63604399895b13ba3bfa76bced70e9d3d5627c8e6889e713cc5714f538ada047470d83c5029d3d46584878f15ea1d9436d848f09a13d3e1b0852f1246217c404804d09f2169c734879307e621242a0840b01923412279c4f3124630a46f98a2c994714ec76a83f319462b527a5c4f902de180279ec3a316313cc66148df289e713cc5674f21809a228c77dc13f0196044272ece5d11293b1e25085a29cbb0e9c1d2879f16b21ecc7918ef90aa2109c1f38ddd0cca10ec00584590c5218ac34f44f389e62b8a6f4c2fb1022224c19080db001a05645bcc4910b451ebe3a783a7074a1d2c36d87950fa206a42918f2310d21ea417d8f211e6201b41c081e70642036c00681591dee124444488930b4513ce712898316f214bc4dc89f112e628b452f84f3142237a47148ab91d8e1eba6f4ca111306297c3a783a11e951ebe1b189f113721d3c1d283a70e96260c3998d5711fe23f44838811167622d479a8e5d03521f2c3d78efb0f3513ce516836316221d744b989f1137238945bc852f1836355c47f89051022321c6268ac51e7a37a42798ab89e7b1d2c3a7804d0b4e3cf2279cac506c6306c47f8811189a355c4b989f113721d3c2798add18b63c8679185a7161138ee2b48ed489e70d8c60d88ff102231344828c8717f6355c4b989f113721d2c369874f074e0bec7a78ad703d638ec2b48a9b009a3c842794f4f8d8619bc75186450cca2a6c1f984271e9b01342334f4b9c3617c27a4c97d1c362622763c3630e9e37cc47f8c2910223cd42d38ec69e8f129c3004f45809a3c827a1c2390cd93d0607f87690a4a225479fc3e70a9d37a660d8907116a376447e8b3b11fe20443a783a70e960bec29188950a9e37a4310865116b53cf67908df498e731cc3994f3b85f60e0416d8e19101620146748b7d1d421bfa79cc1eb15ad3cde0268e3388d238cc2354de3808200ec6f189949e6b0bec79a4f2f9c5229ea775ceeb06f52de65bc8ace9d4719cc6204e8b8746389c52a4dbd9e463cbc2538b0896f338945168dbd1556169456185bb0b6e2de26decaab15c637cc6de8c73920e22d46ec4b7981aa0d843a783a5074e0bec60d8d5711fe241c5cc8811116a2de418f8dd903d6078475187970106316c6398e8a9e6b0e0c6c34f33835226dc3004f318e961b543a783a7100a203459d8843116a153c30083e709f22d6a797c7491e461bf42578b089e5b109c2344f2b83c20c7a626c2fb07063132751c0d506c2306c6ab88ff120e20446168b791d4600f401d813c9b7b1d3c1d283a706c6355c7648df311fe241c40888b516f226e46de4f29801209e2764c3630e662c8c73b4d5786c63b22588cd5716222512793c27906f93c961c3874705120dda6f8c6dd1be13c8e1d383a515e93c8626284cd08d123de35d88f69c0f0c047034bcf84322f3a78bc5b91479271625885129177271400c801d003622ea717c4cd1bb92c466ab8ced1622355c1b183611e2e16a45618e2f1e313c5e55d8acd140e37b4780c5af154138be6f68a049623355c5888ced94462c562d48a2096230bec6ab8385162a2aec5888e2f100a2df46764e2f9622394c7628aa105f60e1468a8e19063a24bc0ef81e101922b1c780890f0ee61d343a78e511c5e35b2780cabb13c2257c4d282fb070a254435684af0b6a1e4c68e8d6d155e1d3c2918923124221bc41483790c8e0564338876d0c4a2b22762c5af1575394e55d8acd070a0bec3998dc791fe) (ReplayFast.packedGroup 6 0x7467c38907185a23f43b98b3b120a321c5fd88ff15362b84571897313e226e44b482fb0bf21d3c4c1874b074e0e9452f86d30daa1b6c3ca8af50f6a1f440e88a110376152c55c8d058ae632a22a5ca1114be2b744f883a513720e9c3ca87b512d23be4213866d0cca08e411b869f0a962aac28d8e5c8a9727cc4ba857f02a2053c072811911d639d420b8d4e83a320441b182fb009a313473881ab09ea04fc79084691e82152c0f0889503a2095a0eac9451a0a07527c4c363150d13c61bc84f106ed34162e68ae315c23e1c1b188ff120a23f44088b010ee63e243a686d30daa2b746828a110b123e2c55c84490cda158c107811d1a5a297a7c6c1cd04f134161b185cd05f63e2c55c8d0b1d462aac56b80d51a093e262e683a314be3e2450885891f16389c55c4f899022392c674836312e627c44dc8c4d1f1236f27c5c5df15893e262f18ac495f715bc57d41d583aa3e243a741d583aa3e264918c291f0f37cc57141d595121d2c36983a507460e9c1d0845905f626e44f88ae315c2297c1b186d50db61cc456e8f230f3e23fc48288fd0f161f8c4088bfb1676075450880510376162470b82d5079e0dfc731831d15ae0324339814b0cce199408a8237088623aa0eac81117a20d8c4b989f113720bec7388f8715ae19cc3338665041e109c0ea8ea315710756408836305f6153c2aa87251e8207840ea836f06353e1e0f586b1063e18d40658e9e9f0b10cc7c1c6570e4a153a675c6dd05b233aa7c0c4f90b7a18042df81a69eff0b6c3824f7b9ef23dea7bec5bf1be93dee2df85bd0f1d3de61c38f778d6e1d1a121cc030d5e090c5994f638b7228da4a2cf63049225127bac7d9009a269c07e846703e60fe43b44f7385620aec12c4f718f361e7c3fe87e31eda385a7b7c2930e8d3db616f828f1ed70e1c3a34f6984b2095c14582de9ecf0e941d388669ecb23843714f638492291a675cceb0e993d8608585509ebf0e8c5a54f5d8aee389a7adc627042619627acc53b1eaf0fb425984229eab211c58481e91a813d4e215854e9d0f077c7434f3f964637ca79dc42b12b12fce2b4853a962339c457a44f38ada14f2275c2af04b1092658884f3049213ac3ab8a7e89d709242798acf14462b2c2758bf31d8937a60e9827897e737a42e68bf306c20d545038a551c5235b25f9cde90a5e0e145f98d6d1e1b0bec2cd8d1d06f203247864de98a5e0e144f0895f134a0bec3a78923124220245f188290e8e3c941bc83770d5a1ad435781691e121e4c3cb806f158e1e3c0ac859d0f561fec436886f03a609e43b280890c4a2b24338864703be2ce41b08de889d7092456784eb1d8b3b145504ef18b82170c4a48df49d8307ac7608e9e9d870bec1c288df074617042e18df51a7603446ee8e7a9cfb1e5c3fd838505f639f22cfc385100a203c3b9891b0e961d1c36d85c10b861adc6fa44eb89e609245658acf144613ac2cf4e8b8d6a1bf258ac3a5074e3bc2275c5cd09d6281c2c28e8b1ad913ae3a489e112be26941b08941158e242c54884eb0bc6166c2da85b31e463cec58444eb809a0d843a4852f13c2257c4d282fb1e16245448b880919d2362470c8f091b7a13ac25786fc8b3f13cc2978b1104921d8c1d18a55074a2b2c5678385144627844af89a505f62c544918921124a20245f188290e8e1ad435b86af158e242c4b48a911cb6281c2c287411ca219c45648abb1ea616d45578df50f1e10bc2778d090fe61344313859f1d59396e1d283a7070a0bec1b08e711b122ce418e8f231e121e4c0f080cb09de1db42148f50962b0e8c52a83a1070a288c17d874b162a281c2c287411ca22b1c0f586af0e8e245446288091cb6398258aca230e961b54564891315221b4c1b0804d12822b1c7288dff0cce1d0421382370ad6388455783f308ce216c59d8cd3069913c660f874d03c2063415b8374849313c458a824889e309242788f189d7b0bec4878b7d06ee0adc1bc891510122434045879515ea1fec3e48ec30a423a640ae81e11d79237e1b088de9e671f1418e4f118b722752778ce6f1e453bae2d98e6e9cfb2ce47888eea89e309242788e089cb732fc1904d098dbe10c46848c5a9c1316a453e49598a4a153a278c4f304920e1417d8b110eae13c42e685d31ada2b042b58959140a38a429e8a5301920e8c1aa831d10223a524acc5d313ba26844ad85d90bb60d842df8e5b0e923d547918915122e20246748e711c321ad473e4951801602dc69d827892930b6c35b86fe921b00ac016832089e309241c284f305f62c447048f3f09e2248c4908927102a31545f18829116a16fc4a889490b7a16a435b895b13ba28143c787c31de20de40c48959121a294a4acc5850b52242c3a08969151e19c47a98abf12b210cc2aa4ef18b7a16a44ee895b16121f344d083a7074a3cca278c2491dc23cfc3a586d50db61d3c2798249162238242784b5b8e9e0e9c4c18b5b1bba155a278cf55123222d41d283a70b5227747788795151e1f442784f558b7e25442de85a90d6e256c4ee8df49e7f2c4427982490eae3d52704c757070a0bec1b085bf1eaa3824491880918aa0c745bb80c9019616f42d48d1d134227744ac8ed30a4a3cfc4374e098e9e1d2c36d8e091dc316a44d04e0986c238243dd88091dca16a44ee8ee09c1316a47044f558b522b024dbc0a9136d))) (q (q (ReplayFast.packedGroup 6 0x37cc2d78eae8deb07441c282fb128a17e460886f51ec21d3c49189210fd620246148be310521d1c7bc837706f21ab435a86af19d60d8c1b0835513de2adc56a8a0f14ba3ea40dd805b1c7a032456183210b5e077c3fc8aa899d705a417d8385121a2ce418e873103c227b4584878f0eee21cc3f987ad04f2021404482d919d60acc76684fb04b216bc0268f3e9ec30e841d18f6106c60d8455b8a5d1c36283a7b0c3a5070a0bec7e98b77063a38640648fdb124624846148be310521cc43a389ed1e6a1ad473e85af1ec13f6e17d83851fa60c7406483a507460e9c3a586d51fb639bc29e8f509fb71b5436982fb070a0c7406483a31e0e259455b8a5d15b63a8c4b48d05141e03547b0c53d15513c1e36d86d51c320bec5bb83a507460e1439888ff120a2f8c5fd87471e6a1ad437b87931bea2d6e3f1803b1c2d1bd64a281d118220e1417d86f506c60d841aa896f136a27b450781bb16b61d3c491892117c620a43a38f7906ee0de435a816916121e3c3d88ac302173154291815702b221bc08581d30aae0f9c3b24b5b8dea0d8c4f689b512de2d6c402880f0ee6246c3a58f790db63b0c5614b5b874a0e9c37a836306c2283c4f689b513de25bc1aa838505f63c1c554851b16b6248c490892518aa2f8c4148ce91ef23f642e185c10db61ddc3cb87c90f6a1fec7b085af1fb60c827b0c51b01a23d827edc2fb03c2093413c870306f613040c4855696b7146c17d874b0daa1b6c69d80c901a205446ee805b08b23f6448a8c5510de155c1f38b5a9fb33de47e74d3b9a763f3e2e185c11be93c1e37a836306c2283c4f689b512de0e1417d852f15863f3c490892517c620a467487471ef216cc2da86ad0d5e3b0c3c7877715aa1b6c3f987ad1fb20c8406d800b1e0d3f660ef824d0c961c0c20e84ef15313f3e291874b0db63f3c064814b01f615444448be31faf3de47614fcf9a763b0e2d985b51be91bd61c282fb1fa62ddc18e8e191dee18a43a789231242315461488290e620de44f68aa90b86170429985af0f1e15443e181888c533f3c76185231ea218a44918c290de93d462d789d48c532ce40f08e19128218a437ac7310b5e2aa2314c74b0db63c8c3fa86d5074a0e9c17d8385063a2ddc47f890517c622543a3862907ce3cd42d986f517663d42761c3a51c320bec5bb8ec31246248461488290e6227b455485c30b8239f2761c3a507460e9c7e7874b1d861b547374fcf808226d44cc8e118e62146c7084e6f9672078470c89ed1f9e1cc411288ff1cde1f82761c74b0db60e941d38b3903c2386417d8b771e4639bc44488ff0e623b0c5544fd5905a246a737c2fb070a0c744148f351cdd3f4e1c28805101e1dcc48d89090e9e1d2c3a38f790e621b6c35a896f136a27b46fa85b515853f4617d8e2e9f9f028c05389ed0e622e1412c4f3f82b2055406d4ef785f60e147174c1195be304455a8ef7154e3cfc1b1838505f60c7446f80c9141a06ec71e8a5b1f9b0e4c4c14ef786c638de1c282fb1e7e38be71b831c98230d8c4f489b1070a0bec6088aa70a3637cc47f88fd10222cec3b9831d11be39ec77b854f0e9e260c717874a98230d8c79f8c1106c60e147318ad313d226c417d831d01922b047e5836b152d3f2e29183630e6223f459d87730a9e1d2c2198f67885e3d9a0e8c1d114593f0629c8bbb10f1218e28d8a1c83a307444a2886315122b847e08f869f931d647e3c1bb0c2d3f1623883eb08453f0e57a8f2319d53ef67de8af49f8325cc4f889b90bf2162c2be85710b0e28445558ab915363e1406a85e90bce248c7d98af50f2a1f443de880d185a228c7dfc16f03551ef606a83611cee39c40d584f507fe228c3de8e689d0b035474247798ef217aa7dece9f1085218e4318a889f0b013428d80d506c20bec43f87bb101221bc29c813d063e313470c83ff07c203fc7684e0d919a31547c2486383a20bec4a28e0d15ae07ac7c3858b0afa15c42c38a1115562ae44318a9a9f0f1d6439f4e0d8eb21cfc2be857115562ae428d8e0c90c70d8406a840310c52ea65d4853896231f340d5454b8ce21cf20e8c1d1145907562f785ed1ce9074654481d5162225145708ae31f0e2a6c0e888ff120a23f448385cd102233a46438773185a152c5088f8b03762ae42b986169f772c6c4204fb999d21bf27dbc03b007e26a40f582569f6b02a405387029f670e947d8c6dd0e993ebe74781eb13c93eb65008fab83760f4a7d4c36106aa283c6828a5c9f4f2dac4064fa582f218727d1c3ff08c13bfe3d98efe9f433a7c44a4f9f815a02c430e4f2183563c82682c1bb1a093e76020803d0aa53e6e3c380509f3312946fa4f9784b6095c15682de9f2b168c0ac81550b5a2c1a7c9c4e90c393e4620286b11cc12c464a281d50ebe25a417d89b913e22b8c5708f8715360d8c47f890511fa241c408882919d2321c5808773185a38640e8854b142206ec7c58ab90ae632a452f83a3068234b457e8211183e064415d808b1bb61fec05e8f268a970d8c70c897313e226e42fc804d189a344c55c8e5d0a961d3436e8b111556035445181870f2a3e3e3e881aa962301342e685670aba157c21380fb08d204fc27a81871621397626284cb08d1344e626804d1c3217a42f3854b0e9a1b743ca8af50fa239c40d584f51a2604fa2a5c7491bea13d437e84ad1cd1) (ReplayFast.packedGroup 6 0x21bc0ae800d01a21f5432e8fc309f6116c29c4b15901207840e983210a6621ba4a8c087011225440ae448f8fa605a4268878f119a0bec2fc8b151e121b547ad8b5a819f134406743758d5e1c12067c6f50fa60dd4067890f0ee61d2c36d82fb070a2454404890d118a0e941d38af5091e07ac3578ec10c69123e1ba890f0ee61d2c36a8b14819f243c3b9874b0db61b5448b8ce9091e0d841d283a3074e0e1458a86af1766033c05480a70e09033e48a88c503d618d431087251cc2202417d8321121e20fc5be891719d22bd406787a910d23cfc2558b78976726443ac8ee2819f23140f586350c42188c730880905f60c8448687eb15ea1e7c4238e9f0fc6033c1128edf00da0b6c203870508be09521bac3a5070a0bec3a38f790d6a1abc3e9896509a20dd42da8ec30f2e1e3c36d87fb0e962c544918921119a20a47ad827906f62d6e0ac859d0eca18944374375870a1d1c35784d112ca1f4c35a8f79091e0e941d383750b863f3c2cf87770f2e1f243fd86db0e96249467489211052248c46682fb162a3d6c13c837b02ba03441908245049a1974260870286eb13444b287d305f617e4784817302d22c5436a874b1246248440488cd10520c847ad837b06ea093412286db0e96248c49288cd19d21c0c260865d162b1cfc3a087591c7d123e1d283a7070a0bec3e9896509a2123c48a890f10122df43b98b39063a38643a581e10db62bd43fa827906f605947758b0889a33e1c4e7448f870a1d1c35a8f79074625044b287d3074a0bec2fc86f71bea1ddc3c987970db61eb43f187fb0e96248c49089250fd6202462a882916720c7473e81e101922ecc2d7876d01b614a42478e5b10de0f9c31284d1044a1bec12c812f0aa63ba468e8f8714f525967c3894a8fa73e1c4c847bd870a1d1c7bc86f70d6a0e947e7859f0db639f472a874a8def0e941d183a705f63cd40b4880b100a2fec5be877306f61d2c36a86db0dee1ef413c87fb0fee2d6c04547bd83c2073412946f59f0e2a121fac29f05e5042e0e88385128a042c7ee86f512de26d44f689650f7a2c541fa8361141e16242b9857f15322adc55485e90bce09d613a890f1d7a2ee213ac51b070a0bec3a38f790b86170435787770f262c243e48af51f66248c4908c5510de20a41bb837904ea05740c4800d0aa610cc3e94b158dea1ef44f689b512de0e1417d85df1d7e2adc48a85730ace202450788df15510fd637a87bd13da26d44b7838505f62c5448a890f10122df43b98ead16720c741bc8fb3183e2aa40f0818d07ea2bd258ac6f50f7a27b44da896f070a0bec2fc8f0f0b861704756880511be396450785e90ae62ada3dec9ed136a25bc3a487bd162a0d8450785730afe2adc55485e70f8b3f6448b8ce91de11ef61d283a713da26d44b785f90bc6177c791879b156e1f2c2b785730ace2a645078aa90f7a1f147ec4b1593da26d41c282fb1c7a2454487880916fa2ce418e8e1903c2343455488df1cee283c2b98ab70bce2c52686c5671a1a179c55b4e3d874e27b44da896f070a0bec2fc87471ef21ad471e8fd90b86179c3bb8ab70fa215bc2b981ab1532283c5b3c0d511be2d9c4514e3d93da25bc2fc8aa90af615fc54c8a0f009a3c2a4b2cfdd0dea17344b2836106aa283c7378a5c92cb25947ee86f513da26d44b7838505f638f42f185e51d7e2454487880916fa1dcc59c8e1906ee3ecc0f083749d7f17942f1838505f63de42cd85b30b6a0de4584882d15ea24a47d94e59870a0bec75d8ecd1cb23eca756c38505f62df43b983791f66307c0c68ebe92cb3f7437a85cd074629744b28361141e39be7138ab70bbe38f67ee86f5158533ae35786fc92cb3f7437a89ed136a25bc4b28ceb101e246c7bc8ac30bc63b0a675c6f5150e0e8c52e874913da26d42e6838505f60c740648ceb122e33a456185e30bbe3c8c55b8e6f1552237c71e4e6f93da25bc7148a0f0a7e39c420e86b5153213d437e4ceb9c3227b44da896f070a1d1c79a86b51bea178c56146f5870a0bec1b1873111fe241447e8be3102220a467487730e8e3de4486831b1f663cd435a81e10dea0de46e3818d13ba3b3237acf3505f60e1448687491f6a1e3c73e87f30b363ab2314c8ff17c60e143a384af10220d8c79a83a7074a37d42f18eaf1141042e0e8838505f625142fc8f610dea3f74737896f136a27b4314874f124624843f5880918aa30a45f188290e8e3de41bb83790d6a05a4584878f0f621f0c675836106aa283c2b9857f156e2aa40858ddd831239ea314ce6f13da26d44b7862906c2283c2c485730afe2a6455b8aa91a77146c4458923124231545f1854f085e3f62445c59f0a360e8c3a586db1a763f6406889151bba222a314ce6f070a0bec7e98b39063a0784314857b0ace15fc54c8ab7141e013468686db09de10bc3a58b9708d134361d283a713da26d479183f587ea1e7a314c38505f62aa431488df156e15cc50743f593da26d44b783850af615fc54c8a0f019639c43b686b509ea0fd43a38d0d1cd139be1c282fb06c61cc47318fd311fa1dcc3a789830e963ecc1d386d51e0e27947378edd1ea13f761c28adf12d627a41b18fdb9cc637cc6ab88ff17c620443a38f351f5312bc79cc7971e713d867c48a851fa62a1c4e7873111fa1dcc3a78f070e9538f65078c11837638f23fcc3a5074e)) (q (ReplayFast.packedGroup 6 0x2c8c18e44f184ea13c4515873f0eb22862278ca1d130224ec4e085f903a61d3c2e68b1511fe1cc46db836513ea38a427841d3870a0bec491892110122f8c41487471ef20ddc1bc86b50d5e05a43bb87971e121eb43ee859d10de074c0f8831b06420d9479f40819452260449d89c1070a0bec50c80811f0e162c2be85710b0e27d450e8a1f143603542cf87490bce3f6448a880906423f3c35b828b1a8d167e28d80d5074a0e9c1c282fb0b3e0c84247808b1fb2245443f8c5510de14e42a781cb08060f8421987a2891f1b6c2178ce2810328a44c0893b138228ac040848f0dea28743de836513ea15cc3978a1f11fe179c5f18fd88f7b1bd450e8981127627041c282fb0e6623fc5f188111fb20c742f380d5143e15cc4fa46f5930224ec4e082fb0ace15fc50f89f50bce0d9460d88ff120a2f8c4088ce91ef236246de448f8b9a0e8c50a8a29091e0d944fa8e2709e3287c2ef8a20891f09d45da8981127627041c285f90e8e3de435a80cf0b6a288213ac5af1441042e0e581f0810328ac67c8a2b14523de466089811276270436d8ec3144100a628d8c350aa100060e882fb128a17e4085872d0052020427887bd0b1615f42b8858704ea24dc1b0800084eb0bec1c2848f0dea0d844be8a01140627fc46385e90bbe09d237ac2fb070a123c37a88c70fa62454487880916fa1dcc46f83790e9a25f4501818d0bbe3af23e9c38505f624a42d785c10b86201446f897d140617a472c47bd92ca13443de47c59d822bd23dec7c506c21ef41c282fb0fa61f544878b7d0ee60de43a68c1f031a166c75e47d58fa63afc44547bd8faa23c43de47d592a6252c15989368f7b2ecc1c282fb0bf22c544908fb30e9a307c3de81eb0d5e1d1c48a890f118a20245be863506420ddc1bc81d30c42063405b8af68f7b1b543ea88a70f792c561c282fb17c620a43a38f791d7e0de435a81691e11229e1598e7f0e811f1658a87c512ca0e1417d8b6716b61f144b28929100a229a494c5c31ef217043cb87fb070a16bc17d8b7d0ee63ab41bb8fb31e51229e3e285c31ef225044b285c10eee229c1c287470d5a16bc5b382fb0bf22ce418e81df0a6624a47668e590bd60de4020803d105631542a94929831a0de441689290e9a3e1c5408e7f0c8d2d9e04380830112178c75d47c592ca1f1458ac94113ca2c544f38b710eb2273a58ac6d51b523ed23e2c38505f617e43e28b1516b72454487880916fa1dcc59c8e1906ee0de47d981e1031a09e43fd87d301152c561c28f0f0bbe3afc4cc8f0d13391f162f18c1f021e3c3a278c08100520e1417d85f90e9213c42c5857d0ae2161c2478b1506c228044be8937118e1f1258ac2fb070a123c39680010dea231c58a880d101e30b448d8fd9007a00ec4be8b4981aa04f258ac38505f6237c70c897d1f9d231e2f384cb0986231c501804d11be3e9c23446f585f60e142478a0113322a7454585df009a3c2c48a8917121e1eec404885f19d21dcc68944f189e216bc44544f1810200a427883610dea23c64e789bd0566275237ac36117661d242e686f511e2243c3b98b150bbe222a4a8c7590c2523c64b283850bf21d1c7bc86b5019e16d444544f180521d241d283a3074e02042e6838505f617e44a089650fa6134437a84f1122a243c404877316720c7444585e30bbe3c8c3cd87950f961ed458a8e711b121ad40d588f112a12c567c38b4892a31eec77d48f1849e351a445cf8714f913c637a84d10fa625941d285cd070a0bec2fc87471ef21ad406781630b6a3cd40b9816f02d220144068b7d185a0dec27885e71e461fd413c81c303a6210c2a4853d0a7604ec3ea80e505662a0420b88f08fab3e1c4fe46f59f0e29e2278caad1a3a2cbc06280331c523f244c540cf9e12178c6fa4081805226c44b589e901021bd42c5857d141a2a9c1b0838505f6033c1c282fb0e8e17042e18b7f0f2e2c2446c86bd125e20145be877306ee0de43a68c1f031a0adc57a42b38eb237b2067c915121e20245be877316723864278408193d226c4014838505f617e41d383a50dea162c2be85710b0e28345538ab5152e237c06a85e7101a1e6c61687cb1146170c0d54029870a0bec067858b0afa15c42c382b3091e00a43a789231242202462a8be3105224343a38f7906ee0de435a81690eee1f2404083611402280c2d78ddc81030bec1c2890d02d21e5c3fd879316720c740f080b704f202140408ecd0eda16bc2ce8a9d1ea62a2a014c2fb070a123c014836112fa24dc5008a031a7627fa014c2fb070a123c39685f9128200040148915121e20243b9874b0daa1ef446f897d1116280a3decaa314f22a9437bc7590a95123e05289bd13aa2d9c4e94029870a1d1c35a8f7912821bdc3de848e800300ac014800116ee3b6449b47bd8b5e0e143a38f790dee1ad41d387770f7a1f4401e803b12fa26740d58e7b027e19463e08890891f28044cc895315161e4c6fa804d10921b6c277874b172e102a159c38505f626c44b589e9141a2a9c55a8a9706c2237c28d8f85009a202c4028843122a248c5fd8b3b0e9e260c3a5854f074e0e9432884cd1ee1033e1c282fb0bf21bd4067874f1246248443f8809119a2f8c414890d0e8e3de41bb83790d6a1abc0b484d10eee1e5c584878f0f921fec43987d3091e16bc4a88b1504f2390404286dd0566) (ReplayFast.packedGroup 6 0x1d1c48a890f10be1dcc3618e6715b610cc0e944299c3227b44da896f0d5a12bc7338f091da637d456d852308523aca205c3610c560e1437982fb1be6355c47f890511fa2f8c4088c870ee61d1c4868c4d16721ab425781df1cce2dc4026840b0e96397417d83851be623fc408831d01922f8c3a384af121a24146438d570a823b741f98df50082119a205c04d1e8a1af446c884d10ea13fc2054b7193a6265454a8df5019e316a278c1d1070a020437984f11f12273c543894b1fb513c604089450eb607441c283a109e22d743de8b151cc624a25aec945010207441c283a50de60d845b38b5d16e224261b0838505f6202c402880f17f62df448d89090e8e12bc39a896f13da2a6456a804d03d61aec12b825b1eda1ff43ff87f3161205a47c6837a96e30e141b08fd116cf2aa47318aa296bb14441b0875b070a184c2e68b5b101620144078b1b0ee6246c484874b0e8e1b4c35687190cf21cc46518ada96b70d8477b44f1810225143ad81d1074213c47d68b1512521cd447f88111ded2c561b1892987a606ec50744f186c213c4407890912521ccc5544929928a02043ad8f9f025a015c0e884f1101e246c1c287470d5a23c448483610bf224a429e80c9070a203c48d8747074e2c52591c5dd1d852c5640789091be627b41b0880d185a3b9402684af114605bc0d587cd100e2c224bac04d101e24244068c2d06c237cc451813d14ba069407d83d5076a0bb410248c38a12230a4b2c56109c21462494c731153123c63ad8f9f0a221a14245861d0e461c6432384e303660b9c176801b040913c64a2808106c207441c282fb0bf22ce44868e19063a077c06484f10a7a1e8a44bc5df0a9e0104219842b085e279c6c047a386c22aa44ea89991516013439988ff120a23f43148be3190e1dcc3a58f0b1e8a3b0a278c6851839074604082fb128a07443aa8c0b155613c41bf87990b1615c42c38a1115722a6c06a88df0a3620345dd853908063bcc56b47998eaa1cfa278c7551512302c55589f312e625d44f889b907420bec3cc83d307a20d840d281b905da01dc24f80d50e7e15c42c38ab915363e1428d88a312461ee45cc88110a7239c418f84031e46077c56b86c30bce1e8a0e8c0810de60bec4a281d109e20dfc4dc89f112e62a2457183631be623fc47e881116760c6c18e81e10192225c555859f01a228442c48573037625a454d8ab9028e146c07d8e7b0aa6179c2158d80912f37cc47e8773120a321c5fd88ff1022355c1b1857f1422313444b48c786c2237c06a8805101a2eec46387250a3632ac55b856f1531231e42185390c3e2edc2018adb0e3219e454c48a7883e336a3b5c0a901463b6a278c3a507460e8437982fb137227c44b98ae30f320d8c6f98d5711fe241447e8b9910222fec64388cf0ee6313444b8aab01aa13c418f8ad703c21dac36181df12e627c44dc8e6715ba316c36f85e709962ae432e856f048e074c54d489792e627c44dc83a507460e9c2bd856715362ae402681d3086610bc3cf808b0fc6200c16f8e1683a711a423384c51f310746040894503a22b8c1d082fb06c6074c1bf859f13e62a24508875b00b706ec1eb829f073e05f430e81510a22016a3eac50f0c391f4e0dd815083a70d8c1d082fb03a6167c3cc47bd95023eac50441d386c60e941d186f307060e042788ad71be623fc47e8907173220443b98c2d03a51e8e3a58c5b0da62b7433786650e321934288850f07d600da0e9c3a10f32035417d831f03c2077c544875b13e625d40e98e6715ba1e8c3a585cd0c26185c28881a511462a6a3d1c97313e226e436f876b9bea3c8c74c8e9a83a71d6c36781b903a513c61b182fb0c5607ac39888ff120a23f45e8881117f62ddc18f8fb701a214d43b588950fc21ffc311861f09e107460e88ae28deb031401941d1810225140e88aab06c61bd47318ad70e620e8c52f89f1137217341b183a5074e0bec2fc88ff120e2044616831d01922b142f185df0f2a2ae43da87d11c5214fc508841d189a3c8454d46f586c60e941d383a105f60dfc1c18381137225cc37a81eb0e6223fc482881117f60c7c747879901960bec56285e31e463a7c71546f586fe26e41b186f30bf227c44f98ad70f3204b402b837115360134398890511fa241c5fd8c870ee630b472e879501161f4440181ab05be050418c89a683a327c4040894503a21bd45554799951228443ad8faa8deb37cc1b182fb11fe204471744a185da1c7a1b8c51116b90dbe29185510a9e3d042668f2283a326e44b98f3103a1074e1ea87150c3907466f983a303a22aac491874b112e0dc41c0838306c60bec47f8811158a074c7918df50f523b1c295852901b63cac3b441d386c613242d1852303a607ac71c41d383a611644b48a5f15122ae46828a1083a337cc491874b112e0dbc1b8838107060e941d386f305f623fc47e890710222cec6168ac5094207447918df5026a238476387250a5614a43b481e10f32384c37141d192461d2c44b837107460e9c26485a30a5614a40e880c90a7a2aaa0e8c38306c60bec2fc831f03c21da40e844a18a46153c2d184cd094237d2278c22505be094a0e9cad71daa2a6a0e8c7b10f9a04440d5813a810325140e88001145202042788275130224ec4e085f9143a15fc2be89f51456306c0e988ff162a1d3a2cfc0d51836))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe6255820f038a0e844238769080e14843e2c86f066e0d2c4e3470d80821c32314c6d504861d2c265845b00821d3421481930d5e3ed437e879b10e2129c2fd84fa84871b5430f86af1246248449288c5119a2f8c6748b330c66314460182430e8e3ed437f829109560ab40ba879088b71b5430f86af08b61d2c4918925118a33a46d1863288b710cc36a845b0c521e8e2e989dc88b7173421986d50d5e1e8c37e845b09d213e4628895f12ae2c6c482872f12de252c2b889508f47010436a861f0d5e239c47288e3118a2f8c3b98b330c6631443a3874d052210040ba84290e1b2c241cc46298c3e1abc7da89e113b2239c46286331a0e0fcc278c9d50ace14ea22dc0410daa187c35786fd0dfe13d422d863311822c6c3b989170e9a1d1c214839902ea0a3458444298daa1abc15c82af1806232437f439989960dc60c98af486df0d0415c834286d71494215855283c3032c17f831c83a71d5c77941d18d1a015424440cf8c7e190425e405b83a20e141d283a3074e0e8404086f305f625140e983990eb6016c0f080cf12de25c44f789b513da297456a81eb06d623642c485730afe06ec4b48a9915520f5c201829f05ce0e7c0be814701f6046408a837107c2230440284bf0f8a18da1b5c6f3019e2b541c283a505f60d841b7892f101e231c48440cf870a21d44b189e50ff20dbc06741e187321d6c1b581e1141e15fc205c4f115510f8600d801d00890dc65548ab70a362a643ad8b3b0aa2154c2e68427086636ac56d87170e1a19920f0c9ed12de0e141d382fb0bf20d840f080d511be2014406880f16fa2eec616891b0e8e16bc2e085c30d5a0f8454c804d114604f40d587cb0f9a1f0c58481891d4107861b0896f070a0bec2fc8aa90af6159c54c8ab706e22454487880918aa2ce418e81e101961e8c5614371809a0d844f689b512de0e141d283a70de60bec3a384af06e220144068b7d16761dcc616840b114604fc06980cb0852148c3d185df1086153c3138f670e9510a625785c51e12226414487c303120dea205c16f03561f2c3e6879b1136179c2178d830b890dc61c2874706c20bec59c831d189a077c065842886d70e941d386f31be60dac59180cf9be623fc408836317c63cd417d8385121a1d1c6ab85f906e2033c2b9857f153a27544cc8a8b114218a47e540cf86e237cc47f8be3070a1d1c257881106c63cd417d890d1aae17e4500897d137a27fc2b380cf11423f2c50143718b1215ec500436b870a37cc47f8be30e8e1ab417d8811121a23f43b98d5706c617e42cf840b0a2215ec342871913aa266436986290e95016e1b58081128a07440e983990eb63e7c1c283a106e2016c46c437186d607440e98399162a2d721b5c081128a074c1cc875b1f3e0e841b8836b00b6283a1b5c1d103a60dac5bf836316e20e621b5c36306e202044a281d103a60e643ad83a106d625a471b8399140206ec1eb8151053e1ef60be839e86d702044a283990eb60e1417d851116ce2454404831d01920dac50081bb0c390dc60e8838505f60d844ba8081128a07440e98361070a0bec3de8aa906e224544048e2e900f178c62d47a38ee6148c2ef88970e96153c3378d6a86e30e643ad8f9f025a015c554837116b6201459d87a3070a1d1c35683990eb63e7c096805715520dc454c804d074629744f689b512de0d841d085f9156e23c456d8807109923c61cc875b1cce0a8c102839f003e0ed40bd897f0c2d1ef6040894503a2074c1cc85f90f7a102a3d1c3850e8e1ab429e853b02fa00cc1cf80c50546157c2b08e670bda1462205c40b1aae254c3d147bd810225143ad8f9f025a015c1b08bb5070a02044a287470d5a23c20e9c1d1010225140e987bd162a24a2463c91b0a221d1c35688c692530e8449483a5074e37cc591cb230b122dfa591c8ff0b5e0bec1c28811121a26f475743e18ee62a1c3ad89ed136a18ac22c85110ade1a1455b87190a361b4c29c88430e960f8420485e7108e3c8a3dec1d303a20e141d08081128a2c8c58a87bd10ea24a23deca810eb61ef2591c1d3074202044a28b2316f224a6543875b12512de60e88b7916ff0d8c1c283a505f61cd447f89051aae3b244088829190e243418e85af0b8214dc3b58e7c96f307441d283a716f216bc4a589cf06c63ac25bcc36303a22dc65da8b67928a02043ad8f9f0a220e143a386ad0c3a06ec02b88f09647074c0e88b15870a0bec1b089758b3e13c62d78ac283a707441c280810de6251427881d306de23642bf8aa906c62d9a46cca0f141221d61b18e6286df0e141d282fb0bf20d845b3857b0ace2424497890d1c322b544d489e515262ac46f9804d11fe18a45f18fcb1e15074e2fc81d3150e29e42bf857b081627f20e9c38507421bcc2fc875b03a63eb458a89290afe15ec2b38df31aae25f449b89bd13fe280c47f862917c620443a38f351f9622820e9c38505f617e41b081d3155227544cc89531be6355c31488ff11fa1e8c5f1881116761dcc2b78747189a2ce43a58a9d114207841b741d386c21d6c1c285f90af6159c2058a99156e01340e9880f12361d1c403880f12360e143a386ad100a2cec4f689b512de18ac1d183a10de6213456d8e6712ea034c7d4484d809a0d845918f0a83a701341b0838505f6313418e80cb070a2ce40ef8e1913da26d44b785f90852) (q (ReplayFast.packedGroup 6 0x23f43b980ab13b6159c30a85cd19960282499c5b50b662c22050cccd13a21d6c4f5875913de1cbc47e8773015a02c47e989d70156276c2b386150b9a1d2c3a786dd0db60234047809113be23fc5f180a1074e2732050c9f3199a27443ad89eb12f202844998fd7137d02ae047808d01223ea405549bf92f2028441c40ab9fa6275c66689d10eb227bc055857f137e1d6c4f589f30e5e23f459d877311fe2f8c4bc80a1011e023449980910e961d3c4e486dd13be148c7ee8c9d011620ec7eb83ac999b3f4c4eb8f9f0ace02c40568ccd0c313f963a78fe3831e15427f0c6dd07521d327efc0d506453f7608185e90aa13f6e35b8747051a1bfa75ac4cf1d692dd659d877316e93f660fd832c9fa727cc047808d012216bc4ef44c38986133c37e4ae98cea2ba27e8c6570cba189c1104fcf88063eb260cc32b018a34aa2cfc3650b3e035460c4fcb8b4a277a7d6c72f164a18da6d1cda30e5d3eae467892519253cae0648140963322544098b189bab148c6ea8e5c95db0bf479549c98ee6303a055cfad01f602b405589c9020a2bb24e4c9c90e5e23f43b98fab1f5a31143a74c3d987a1d3a7e4c3f30c893f0e107866a9f7705440a780c502553eb6047808d0122221c7d64fb18a46277a7d6ce7f13bd3eae05880ad0b9a175c30a89e29f53177c4ef4fa789fa18027ccc6370e4e0c7a46cc48b11b212327c6c2ef0e3524d639489349f0b0d3c00b834c9f07008407b4f7186560c9c0be8f709eef0cac19386470c9205f425d8f71854e01da7b6c5d70e96153c266843a9ecf0abc7d84975966e2cec7b0854f0aaa1b7c39285250a4e25d27b0cb3716763e0a7aac56b0a7535de2948d7682b7168c0c5816902b53d4e28e8af09e8314442bd86129e7f19ec799c22f0ccd323635c8c8c9e63272400d8019003a23ba794c5110eb61872790c02f005a18ea5ebc62d109925661d18afd067e1b4c5eb48b9937e006c00e8019117107561ee89588027004c0ea43e180260f82365c0130d952036009880c9d23004c7484e75802639d204ac0130129024e0098092808b004c02240978026025a023c013008d264e00989928093004c024493d802624f2367c0130d9d1b1e00986c69a57004c6954b2d80262cb203bc01300ed3c3e25d84229e1b177c3a54f0b89661272783c6d30cd93bee14c82809def004c77b4d3386b20be4699873086e3130c1b84ef78da61b5449e88b69de307341114629880a0ff43144eeb8dca19a2774c55309961542583c1e903c62c1a76fc1e505fa0c7a76ec10502753b6e347873a9bbf161c6ef4b9f973e14e276cc0d5175d3b4e2c38c2a9da31a443a14ecd8eb2302a764c04d1cd238dc23347098e121862761c67b189d2ebe2018baf16b91cee2c3873a9d83148c2e7854e9d7f11542b24ebd88663aee2018f4c9cc701347314eb18bca1d3a757c38d01a60c8a756c5e718b53a8612180249cff148c73f4b5d83d62d743938b349d370fe431086369cff177c2a84e7d8a121c62737c787009d398e21684669cbb177c3a74e5b8a46173c2a84e598e9e174c0574e558a36154a68bc185030e1d3a4aac2c305e9005e166823c802b0b3c11e40139a2e255400b8015002623ac2d780ae9c7b06cc30a4e39860a148444a4e37898213fa591c40316462fb22e8c7550ba138be27c87029c5715b429f4e198fb607c26f9c4cb0cad37763f182229b7b079c7684da98bce10bc2a74da3993e2f0a6c5c1950255360e33f87409b031d3c60f87789ad7173c64e4c2b8eae30aa5aec1eb16b9355e7998746899313242d14d4787560d040c8874e9a771ae42558e609a270e2c7bb4101875604041a04d0d8e66341e64f855290670e443bb883299ff162c3e94cf990360d0a671c77710660e3a66dc84311f92ffe10c835d17fe1cc266ac3a71b1533061b2859e99471b6c2f3875099331b6c2ec874a891f179c2474c51845a0ebc1a84c1d99f21d1a602c3a91b1e1d3229bc537063d2eee3728ea69773078c31a4bb783d62ece64c8730975306740a34b9785de09c25bfc5711f0d2de630f82191a5a204c40b8bd117f6321c467863304b211ac32c86ad05aa13a466a4b718c42188c3b24b6784da09c416082f496bb100c59a831f0e4a2ea25adc6d51a8d2c8e39285388ca3194409e4b158c321ce430a4b058cca25fe33586f1047507060a8814d032a07024bac65b0206384a4b8c6af0049254620283fd160d24a62b3853c8d971b2c3648076923708643128343020e1db2486c0f1065124262a988f199fe196a46ec435086e2bda441c51b01aa220c29c48d987d6115a464cb8d0e61231e1008646914313ec7aa88729133231440488978c6a2136393831a833306640de480f9f7618ca406c2010d961b24193832b02fa01da3fcc9e30036006446e47c58c460bf4437462983ca2c122fdc74d041e33c222dc38b0d761d1a214c62305fa2252121c6af0c3e1b54121874d0e96064c214845b0cae301446588d1119a00bc2558bd117c630b44738b330e8e3ed437e86ff02ea0a443cb879300de1e3c26285fb10061eac43b879b05ba13ec003803d007600fc4d28cbd049a100c06e8c6d027a2ecc4da445b8daa090c3a6842907421d2c30f86af0082116c265862911ce239446288cd17c62ccc3198c5118061d1c1ee820f095605d4148870d0ff2214c21c85470f89) (ReplayFast.packedGroup 6 0x1da88fc2fb16a52e7e5cf872ea23b2a9c28d8ab4a0d341a4511511ba11a0c9a88cca670a362992883d1071545445e6dd8736a22b2ae42eb8acea213442455851139592175c5595111956a175c565510f95b210cc54b510d956e175c566510b98921d3a884c5d7158d441e2dc8ac6a20b16e453f5103894e3c22750cea111514406219851b08c22dac43c50ff80e601d41cf503d8eb640f25bdcb7b13b543f6100832e8fab1d6c3ea50fb8d5e2d1a87cc2e321ef0ebc1eb50f585de19ec13750f38dce1ba41f050f1881a121c877c4b107e143b603b908d20c943ae0fa902a90fb144443e50e98af63b52873c3091085439633a81f71655438e0fe832ea1c31e240274e2b81e238aa86fc6750ccd37be0aa8dee8d8301bc46d86c0a1bb284457085f3159d436e1c28fe91faa0de286cc11d06a1435e2b49046a1ab15040a2853a8c0b181429d50d385c609a2868c11906a1433e2278048a19b04941d88352a17711441d883af2175432e227866ca19308c433d90c7a01e34fa85bc125216d4316685856909ae25b2861c2c30e3d430638f86ad17d942fe0cf90b6a17342e41a750bd876230241d783e1069d42ee00d90aea17319b485bc6f10dde0f8285ac6eb0dda0f82859c7210e320a8417850b18fb61e4a857c44f08a2006402448f5803a006400d88f4a15b08e47488564a157125427384b707e138de2338e3708d50bd6137826d053a0bd2854c077083e14ea853c07302f203d430a4d2b9a5603dc038820698630d9c0268737186204f2852c367009a2d5a851c66704721dea850c29d05e5427e26a8452a13b15fc29e509b83f60caa84cc969029d425e101808d0c954256172871ca1270d6439a50918a362fda847c2c105e53e8e2538fa29a0f146c683872e98e316247fa811d1c3634a46388c08a11b0e5c1ca8076a11715ac2ae50898d2a16043a0508793fa0d7c52541998c3a0664309508583ee1922841c1f5064d380e3338e030cd542060fd864a9faf0e1417d8dc6926723fc47e8be30ee624cc7eb86db0bc61d2a499c8fd0ee63ecc47f8be31ef21d3c60f85e512662bd283fc057090941f613f801aa0f719cc3bd4f718866177c54748678e9a307c433408d811a3dc27bbc08d1eed004e04680128d970234365480d811a2032748c08d1d21006e046801a8033023400c401d811a0072367c08d0d9d1b1e04686c6965b02345964057811a015a02cc08d00b11086046842080ef023403b50798a362bc283bc51f0a422be283ac1ed16660a5418d50739cba2b12838c32b03ea0112837c17b121941b6151820a917f023400e88bea0d7023410088c70c9212ec7b84b37966e2c0463b8727068541a652a82191591419e1c98e5ca0cb03b41944709811a19f424384830b1a015a383c7070e113486046801d1a41403e046834f0cd6403c3335063818a049a276c43109da11a2830ccad13b5417e046801b0032007414b505d8f521ec282dc2c90501416646789250daa324a768c7571da1415e26d83ef09392d7e3408b5ea0ab048c1a9505383ee0b2a828c099013a114c827c0210251413630b87130c29412e0bc81bca09319bc3335047888a1572822c2ef1a91410e1af8a2ea0831d6c7c6503f89ea1004230503d8376186a81dc6930e4504860908092a0731ab42748718938b134c4e2503792422bf2653c3a30602329a81ac3a306020d1a819c113012540c64a28a30a05f090c521502d811a182c0dc86c70e3d2e6e0268b9aa05708ac13650298ae21572813c2390ccd409644a89210ea5408e2708c08a04317a43a7818f0aad407e5188301145d407653681eb142d406e53886af14d90f86046801907c13c6630f86329d8b3c6476250198236157a80bc22d06954056046801b003a0064475501388ae4046244848b096e1092807c19d0841403602a8270a0170b3c73a5009824a157a73ac08d1ce93dd60028f7492b30c044ac405b8616016a000c2410001092618582489eeb00f47ba48a1815222827cac51d1f2900461f1801080b7090402d4b07805a2c1a314c02d0c51237602088dc81030c2c0404e13807e384a79fc363176d335e0528cd69c5b259c71648a78d9a229a77dc6ed1e7d0dc60548370873301041cc4de9851237a274bc2c71d2d26fe26d89be83b3076477d50078912135424648b7811a006c00c801d116d347e0468d1e8ef71dec49ec08d0032007400d893c981302346044e75803639d2802caab1d3a2ae2442c7c11109400e20e8540a0030e8c6964fff803e07ec6954ffd81960c7a4bccf6712f13fee07885409ff3175c7fbc55516c630fa7fac11d069d3fce1d08be48067007c0194ff19a56306400f8f849aaf0e146ab4fef8d163f9a7f6c5d918b53fae078832a9fd30e143a34fe78b0a1d027e9c291051a094a5e4c20f17913ea667c88d29f3f07641034eef816a036a706c2290695367e2c180f11b39225e5e88811112d333600f81d71a5527ce17c834293c7188c0e2863481431b843a682b913b502460f6828d0635023e1d0874f0ba6277a046c9f30142278c047808d0122332e2d489de963f0be46cf49ef804200ca4f5c5d91ddd276e30f865893af075c10349d18d661e3a4e6c27104de075c10549bf87de11524bcc6dd0e0502c63568b1e815b383449140ab8a46177c5e140a1999a27443ac89ef1fa6275c05880ad0e5e))) (q (q (ReplayFast.packedGroup 6 0x49f63ac858b0e8548e640a83011a7a21bc1bb81891bd2087c81a5235832a06f276cc51b1d730d8476c48419d7221028e0cacf158e48e45645101a46a2a8a81cc2a300ed210628d861f10822c6c20191c1220218cc3699038a4f7321c235527982463e1293bc94514dd49d675c8c6ea4e7161c7c35271810228fa937c6d515c149b636a8ad2a4d702641d89269847a0d2a5a9c01b16a5499e8bd891ea4930064924526583be31928d6d1ad14e124b60788585125948a6631810506b648a44485263911e21e25bcc40316f10cd62018329064e03240ef833498eb10cc63a486390c6287a930cc23143d456e85e915a96f301341d1835b16f1497e48a8746a4bb00840935159a2b2299292dc355148918a606b86289cf339e455b52598406192a8fcc4ab23f1495e51f861f1481102631284088d531aa40ee45d58c4a189c3b488dd0baa153a671c9cb19c549560cb819d029d25c600c801b12e222a2929c1f5065d494617483cea49f29948e18d2d149d49361b1892ea497279c90c89d2a493006c00e88a8a48f06e430c49398e5224e2922c1170089490e358878f1dbe0c7c72086310a7118a60688628a48328c41b289faa47f0b1c0ed823e9c0b131c702523d85460a7c1344b478c3e2d1a0dbc58901da06dc6ce523b862618da91cc243159548de492861519d213a437e4227844e434a0bcc17902f60ca291acaa704862aaa919cab504862ae2918c0bb01b50aa617682a8a45f160c3f8522d9c82439c3b2522b884e315a816c2e70dd240b2914c81b068941fe30381bb20fd1fe600e87f89c932f444088e49112903de00f80f6a44f07f4134522593aa100c3b5520b8f12482a911c313173d4886706894d2321487e53382fb1471487654685d71521486e31b84ad0d7d486605480a313b210cc2345217862614e27becf6b1ef94856177875b211a0f42909c2b90e993dae35d8f6aa4231e24439804f1c6d483e22d878ea41b1d6c5e5520b809e11aa904c1bb07b1481e3ad81b3179513f60378b0910ee13f264dc6df086e195a27ecaf509fa326a902c23d06a10aa613e82a89a43006469052038a1a12f2900d08d07a547fe746874d055e0ae412951fd888a110485e894d22b547ee10b86e113b547e62578632a3ef2f4435c84ab1e313e7e020803f0cb50a6614c8f9ea3eb109c07d8562a3e7101435c863290fb06ec43e51f18a2215bc30951ef81f604fa38bc75b0a1e1c5c284908d217a0f428f6d0bd0699425e03a9096a3d702348978326a3d329c457e8a5aa3cf170c2e0878e901b0804406864aa3cb0454022463f8c7e1b2404651e381da0cba8f0c6250cad477e7f48a32816320445f18fe901622ce266fc43319be352a8eeca3506b229328edca3706b2293a8ecc301179d129609a88770949061e0c88186a3af0e1417d83769237189c48d51d586c60d9c4fb44eb842e13aa0c3c187027d12962338469094a13fa8e9ca1706ba29228e8c36102793ee627c8fb8a39f2a6c2198ab8a39b184c1e58614917f006445f51cb8ae640f28e4c53b0a8203c42cb51c78f361ff416f51c5894201da8e1ca1d0432293a8e0c61f18dd46fe52a91bd8b72293a8ddca3703d628728dcc10513e546de28d8bc2a36b292c1ae8a18a367135c272871ea3631384272866ca2ab455451651af8eb636aa8d1d1a3154d3a8604a809701263a828d6c24314d946ae11c834aa3531e0453a8add15c228b45238a5f1b16086436a8afd06aa32c28d3c6d50cb946962c58f86a2f345e455251a395c216e45655179a2f22b728a4d14914c1468608c83e0a33f0204519519d8afe1fc28cdcb871cd146668258616a32f29c40408a4291db2dac4765173a2e61d2a8cac077232703bc84e5191808a011c1a8518f94d6175c5334e818e963a04542518d853e0e7a776c3591dd9462e1bb818b02b94626381828f0df9333e1bd8ccf06f12dde5bb893ea30f233c63b518581aa2e7a8c1cdd913c1460685881eea2ff05cc5cf517d860229728bdc0c5008945e62dc8ac8a2ef0d641b289f8a2eb29b457e8a56a2e7405436a8a5b130629c280aca6f13062962750c019202a22dc00d8ea0a2e3089c0ee516f95722aac5238bfd142145b63578fe8a2d707f4193516994ae090c52d516795062a04544916584862a128b1cfe9147945860d98f28a2bf0e141bd515d8ac203144c9501f95722b745e18a9a8f031e0480f515b869a0d2c022823307c145661d18a4ea2af1bb4173912699771dcc65d4d8b94ea0e8c52f492d82a224b46c5814ca2ab07ac523515394ae0d6451f5151833a0f825e7c35d179d453e555851b157145365328081146d451604d9144a297299c08289fa833706740cd80c7012545261c28a32a28f423419450c385a2430a8a2c09d077144c656a8ae322622b6a8a1ca5706be282286dc2fb21b5450628b84e6a25329cc8948a2aa27f12cc1f68036a27b29d45168001148d0cb6846832ca27729cc52282fb06f144e65338081147144de60c834e9dcb3b9449b501da03a28c289ac5670abe15741f0812308960122238c47122670fac2294b5380320092416cae5150d1cae5a9882d0e5544c61218adea25f01cc03a839c855307e4154512da10e1cc2895c74f0e9a444436a9112a253000452251278eb61c7a891d123224b251453a5123928a29b4537824314e1448688d80f303f2) (ReplayFast.packedGroup 6 0x13646ce934715de06ec0da8c2108ae0f84222843f09aa4d14246801f022a4a7411f81fd04de01dc17784191d39115e9aa934702260154171900d04de07d41168457022e11042ad92ca89b3044c9aa805501e2038c076814316e645ec26c8489087e11041f0812b05c64b0a5b9c02303ea4a045b9801b268a111480844d9a2f61034846807705d24d2a089d35500aa1a049ab811307c2111c9a3848b01c613646278c410255044e340805521d64d54089819d035e024c6ce844301da122c24484b726b342349288076a6af08bc171826ea6ab15dc2c185890b1a4d4e07d934da69a3b149a8c72f15c54d3e5608acb1cb62ad29a6c8fd16763b1455c8acf1cb62b1274ed2331a864704898872f11fa2cec74e4e459d8a39129a5d34904de0f3c1a4823ea693027404c82e304de30241e7534780aa36742458489036a12dc871d08d21c601da22bc23f013a026422b5345808a04ac9a1c1f5045209b222bc457004204aa9a0c19d077143c622190f09ffb0d9417f8ffca67f19cc32244e589b2139430d533d81e61d0419586410a8541be079858520de054223dc6451b4a1c8c23d8e1ca677157c08d92e29ad7148c6b5533994e6355c5225337841e19a299ac18503060d02999c35f0e654cc633a906aa62b4c545544b53803a2d4a997c3e11cea0d3a996c15d199d231e33a88c6a65728641b389fc8f6f1edc19f5329846e0d2a993c66f0cc94b8e00c92e2a20b441453c532582ba071c1bd51e79ef2479a98dc6d926354a2e180928a83b7076c11d532394a20d6451c532194b60d64521531d86b24c7298fc15d06f54c7617c9078a637087c4ed53198462437a72ac041007a39544ce531788062e7a98aca9908062b52989cb2d03fe01da988c7d903dd4c3e33892dea61b00f4623530b8cfe3cca1cfc3d107ae4234153817b073d4bb634092eca6132b245508a91236e2aba983c2ed0e354c1609f89bca60701541724faf93863ebc4e0530195ae215456e51b9957228445238a5f06ca46e2842c68d2109410e8bb904313ed45a63399168a5ff110c1f852fd80ae121a15fc2bf03b1316654d8ab918b22b5a97dc79b1ef52fde3128bf69f8f15fc7e351ef884e11748f742eb85d607f413852f98e5e2c9478c52f7970e11aa8c6c3d3231a0f5a97acad7148e3cfc5165163a2c629aa979c1af079d4bc6289871ca5df08bc86f52ed845e19a2975c23105e933f667e8092a5bb039429f50c38d5a430a7d4c43304320d6c0828fa918ed3cce3788f32a18f08c486343efa5ba0fbc96f4d2b9a56247a5cecb9d00354ba627084e50cc918e616282c10ccd137e2e18b0a8627231431c831310dd136e26f84db192d4b9e96f8c090842199a023c047009219aa972c4470e114b8e00e801b25954b8651f82f914ad4b7e335900b0cc91dee377877aa5bb137c26d866489c7199c271866aa1e743cc36386aaa5b74b4450852d984321b5465852939abe1d3a76ccab915562b5c54d8a47145a3b6450848bb9172348492488f5117a4a4c76c88baa5af0a941054e218046388296aca6d14de29c41218a74a5a701641385233a4662aca968ca0b141a090c5045165a2ca2a0a8b4c649054a191282fd16914b12de6949905f117a3cc469088b9116e2de4924502f9482291c8178a3ea59f035419052cd92c626a44f28b0aa59701240228564a593291c52f82f9148e297c50892c786ae32d2962c7571a4d4ad608e92b51c350b9617292c3845a09ba960cadd1d4a2b5a95fc7230e320b1417852bd8e523ae295dc12507c14ae6172826e8a2b122c24484b70a294ade1a78c09069947be8f7856498ff047463f52b598120d3a658ccb10e9944069368c929a87440455246cd8d9a350a959c07104062cb2958c68b20d507560ea843aa3c310d48f052af8f0e1e3c02881e704b517ce21985f2a55b0fcc23346fb87e6394a157c2af0df62bd40c28600a557010401e803f12114aa62c68c209dd33ba421d4d5d8d1e3572953c3d905860f4a919d233156145a68b48a5ea54b2d8c4c152a38d8e449a950c58718d145968b28a809baf0c046eb529f8d1a41aa94ec27104da0b0411f529b831234f2931c30124c6327294cc75b05ce1b0c374871aa52f1a543a14e0b8e4a382c57052958b1a30aa949c019003a4a4a45ec019003a006c45e5293803623ca25cc4b90a292fde292843517ed4a4617481ff20194a3e2c481b10c2d36862c485111b4149e635981ed1665175639285d4a487007c93c507f872e4192759c6b3248513f66ec84fc91433c844504d419e4235024e4c5e7139110de21b8eb28c17182c83f51c7928e338a816c0a7238d2cde10c8b3680030c2c000421b8c4e086a4b8c01d12e11836306902ca1cb008c87250c5888a43126abc2fb1aad489e1749226a2bf0bec8af4c118ae63042576c36315d93a4611c8e90a51b0ebc80b4f0b861620b21f6c3ed1e15086e36c821b0cb14a2e30f8cdb99b61cba944c0b7199d380688e8ab5141a444470052878e46369428952858806298a6b2cd6515394a0e100832724530f2413851c3a5020804138826d05c608fa8c3ca65154a2a745008a4f22b22a2c50e91c3020a10cc81a9229102e1c948c34c838a4e320a940c1fb1eed48e636a83a30e9a24844148be312460e142e185c11a263fa43c787c30fe648e293fc1fb1655210628d861f1081)) (q (ReplayFast.packedGroup 6 0x11642fc8047117e006c00e8019009239d439788fd0ee602bc01886810cd21b4c3a585e90bce007400d8019008e22fc39788fd0ee624146748049008600e473a83e1004a25c437e86ff094e13ec7b38afe806300c475082ef0d2609ba057c0270d1a011c45f872f11fa1dcc05788b713be177c3a58cc30da641145a940af804e1a345e040278036007400c82af004e02ba1f0c67b1dd5009e2ef8523008e22fc00d801d003201240218027007239d439788ff11fa1dcc59d8b751cba1d2c73f83a1031e1b4c15e91910cd22bd479886751f4222a2157c8bd008e22fc45b89df010f221c05540479a3e011c0438f870ff106a673f85df1bf9069e29181a6808f021c3fc8ccb0036007400c80490afa162c2c3804703524c3c33f8d2b1175011e00e801b0032011c0d4cccb11ea006c00e8019010e1fe42be88f30a36161c45e8b79004a22dc4ef81a78bbe3392043c087117a006c00c801d16f200940d488b70daa006400d801d010e22f40d481a7116d06a633e8046834f332c47a85d70e96248c0d488cd034d06a66658fb111e9069e66588f523c2175c043801b00320074021802707c239d43a58437124631542a881a90cb22c840d341a9917a17e466588f516f2006c00e8019009200c41f08e750c3e492434485150b1a22e464e81a7869e23ba043cccb11ea006c00c801d16f200940438fab116d021e00d8019003a021c41e867f008d021e043804d0036006400e8b79004a012498788a909f2332c47a8043004e00e42eb8ef703520abc7348401192624944938ce9116a46243818f4b0c020b640d342af8bae13e442d8c8710be1dcc45988e70ea23d2c8c48e650e061bf458482ae8353272442d8f14810f006c00e801916f20094024930f115213e466588f50086009c2eb8ef70352021c4e4842f115a238c42d903f1e9627ac8c48dd08353332c47a85d70036007400c8fcb00924c3c5bc80251dee1d2c00d8019003a2de401288a909f2332c47a8043004e00e44918925124e315467488b52312399437e8f4b035225c43bb8e7f113e17229b5c5cd1305332e00d801d003223ac4c9857119961fe25e0c019003600740234993803a006400d899296f3347c73a801d003600640188bc11a421d5c9978f3126aa2d843478683117a22a49b688f517b64dac5bc536d916e086400e801b003210cc62b88d1111e02ac0574bc18d222f02615c58118554dae2b58992a6d3142c4bd53678a2212128add15b11dd4d9633986689f43041c19c8fa0a6c710cc82c8c5ca6c34b145444e5796c22a225cec56f0892158a36cc1071642197432d86d91cad027e01a809f04d1045e08d8117173a01129afc55b033e4b7a9aec34b069a08dc062497f92fe37fa85ac7e71d4e046c85a50558e520d9418e505395d2113c118867509c64c6482a8047076a414c95d52978eb2161c94b4fab8daa3eac2eb872519c93eae7d58c6ea4bf16143f848999132497a9adc5d714f54d665578ab90b522ab2062c91f018a34aa9aac67716c235345448e099c1229fa9a9caaf0a362a829a6c6ad0e8d3cbe79784669a9b19dc3aa873c89b3353426c8a9c9317262c530534b92ba2ab29a3c5af0a724d1654d840315ad353626c8d4ca5bb2a24961c5af14f14a764c58d2ca44f027417851c38bde15c42af516b8d221d0236bd26f0e9510c610c84310dae1972838d07120c543be8b5807692cb15ac4b28b2ea0e3026c0cf8519211527462c292dc8f5f1ac44e843c58f5e0f1470d5013840601da808c23116bd40362138dfe85af10b42188af6835313e47a586010306335c0d487cd16121acc16b87049d3b0f7421c4d9f959e31f62d28aaa988303c46204c478cfe431a620cbbf123d2e4e9328538887704d442c851b1cf6153c623800d08752366491874e88e7313c57483b10841115e2218411090d0b8e3978b9318ad044e08985830b12089a089c11300aa05340788473044f115c7228ec51555050e1218ac08227044c46c811b022e4d540a1811d00aa0ee417182cd04d2489c0fa8077008a103424c844107e1050e0768115836a3672089c8d90236045c9aa805502260454220848521de4d540a18d9d036a438a0a1c0ed02864d6208ac04503ea089c1f08445090a140488d411391b2046c08e81170226015408a8143036a31041f090e3081a01140fa8226988302748388023081a08fc34ad22700ed045646c922f022a1a341f986950226046c349935500aa367406480ed26b210348bd81c303ea089c1f08d43226231048e0872f173e372c63e88fd0e4a147428f8915158a26844ee895b158248b47bd4c418bda356246cc113022a1a54349868d11b204649178d9f019203b40a18e9d201a31041f98d43226213645cf500d8a0a142c1f083af26b1310602a9355022a48bc34a86930d1a044c07d8c4109093a769178113022a1a54349868d01f63a726cfd22f022a1a549aa80fb1b3e367246cd22f022a1a549aa80fb00aa23647dd8d9f83764d3246cc11526aa06bc6ce80ed11b131062138b739a8644c4683923291b306749ac819f0d2a35649a944d98a3a146c55644579d8a2b3a08ac11326aa015408a809b023604640d791c31b3e115c011901288af04549aa81af1b3a015408980ed0136046c46c8119253a07f403b819d064a142c3d28d9f238603ec6108e9c822b044c9aa80fb00aa) (ReplayFast.packedGroup 6 0x497c1134d61902a2c5c1d18a6a9a571b841d2874c9a4b29544c18a6a9a431d6c9234d1fa0ae1aaa66ec6251c290b4e20e9084846b006411a907d0de20b4a66cc5ef1c790b2e11a82cb0ccd332e2278ca38aba17b4635c56126be15725f8c6cb17bb191c3228203083e01da5c8c0f30a792de63788f4296c719cc592d2e925bd2bfe53a8acf14be09962e9898284c72b1c2e98abc84c30254130867f04c90986130809515d21b2c356826293273c844b14263a11a127c1bf8113061609044c9802b04c62bfc39788ff120a2f445f1882919d21d1c4f889b915c22a6c56b8ac5268a29d45f68e830a3a45fc39386210c464604142828b06ee0dec37f870502ae056415e84ef15ed2bfe2058ae293270dfc089899304c614745618c1d1589264e5bc8b25183a2aa2131caa9183a2aaa130c32901c60984841809284c3098419480c9012a044c57486cb0d5a113c19381df132619fc131499383be098c132d27d044d098e26c8aff16c62f72130c2630dde098419342638652032404a811315d21b2c35086650cda19fc117826304ca264c00c9255035e0f643ae857309b22c945c88bdd93aa26644a98aa715522a7c5328bc192661cba5c8c4d916f32c945b1c40b173e16bc6928abc964b2b8c5559345173d2c8637786f10031098633282610cd92bfe5718a9b15ae2aac3978b251d052ba60398071072e03b487e86d0932708bc13192f30031257655b81a915851d4652d835f141912ee2b2855f0892166212ec5230ea1025604b84bb04ba025411581f50d4f1a9c0ee48bf8cf60bbc135425d81d6150204ac09506fe025c25d8ba7096a024c97f83f11326113486780f1064a016413388bf04ba19ec5cb425d8d5a097245fc67f24521cf2133d0bd1a7d0976574872f11fe23f45f1877316761d1c4b989f113722b8456b8a5f158a2ae46c58ca3117d025604b84bb174e12d41948327121a03ac0ef81f501264bfc1f8825d0a76109c22690cf0cc6197c33d867f04ce165c353895d003206cc1e783a1076202524aec2d3251a0e8404acae90e5e23f43b98aff183e00fc5bc80951cba41cc5c88abd0e4a43ea04ac9d912ae2ae45908a668127024c04a425d864e07d419480eb121a025c25d84b507e214ec21390cf04ba15f48638d6d26b225745038a5514d64a944d7495d92ba148c2a78c5512461d3c2d48d8a92bb25745298a6907463fda12ec0970976243425a92ff0a760ca4075832703ea0fc4867805926ae113400c8b630b2e06cc12e4b9196761dcc72e895d0aa52de647e8b3b0ee623fc4b589e915a62b0452d89b1117e2ad212ed0c70d422ba4333820f04ba0f3c1d0872f15ff23f43b98b0115fe2d4a5b1d355240e165a04bc9b3211a43ba04ac097012a00625a9c99d13b2255c55c8a67156a2c864998aac95ff39744ae8a53206a29a2574ca0f158629745398ab70bbe148c6b0898295cb41cc55c4993a28e12ec2a044b18dca01d4362871d0962264c35549df8d8a143c38c49939d2e2e0249ec1bb127925c60ba8eb2927b16246d748f581aa07ac1aa82f9196a2e445ae47438af21d0a479c6ed0dd60062477c6190c2e14442ca48eb80261592471c21918d922fe69b85230bbe397473f85c91f422bd245ec447133522ee5018a1f151a2a7475c8ab0907b299c1808a508db3298441e87330db22a144e7899112962a244998a7c8db329f4379883d1496273c4c88a6113160c0436c88bb0c9e1b9494e820f0cce19ec3988a1911fa08543b98d4710cd22ee41e8bcc91731dcc58089830a92381a45bcbdd1c0d00e62c48055007106667d28198837b05e40de48a981e6066241eca8915ca421c41880f1213a3822418d2dd14f91fe672e8b631cfd1d462ef8c6b1cb91b6636c8a4b0e6223f43b98b0113162f7c3a78e5d14fe173453d8a610ae6381c07d855e8db32a245419087225a23fc48288fd14fa2f8c41488cf0ee62c0436c8a8123ee02844c58a83100e292c4e7899112961d3c2f28a610f362bd4180929d1ed61e3c3fa821d0712055466746d9949629844c58a8906022d2c3988a85179e3f5c3618a19106228ca303c1e500163b7c18d81711bd5108698c905304622ba4210819d069d17263a582bd0e9d14563468b6c852f15c439f40479e1a2942012c4bb0a75007620189fe803715ac224867d1a1626ec28a4019803a006c00c8297004a0e841d1919111dd009602388bf0e5e23f43b98025116e1d34369893c8b1b01342524025804a347a157c35d04324002012c01d00360064157802506020a5a012c047117e009469082af003a006c00c8bcf07460a5a217cc5b0dbe132c32e43e18e4e0bf417f876d1c261e7c3708658855f007400c801b22b502be47e8b0104320d7448288cf0cb21c9c1a1833f031e189432e8f5b16762fec66f8105020e23743b28f9b09d5010e29185df02b633642a740259a3e00943fc8047117e006400e801b0e5e23f43b980431e620a5c1d18e58811f1b4c355404986fa34f41438278808700943fc801d003600640479190804b00740248025008623d2024c04916a61d6c0578607265e0ee460640af804a264c47a4049804a23d402388bf003a006c00c872f1dee23f43b98bf125c5010e00d8019259500e62888693091500c62ee8523178610cc66e85e10db1009600e801b00320094475402785de1a4c6a44025804e)))) (q (q (ReplayFast.packedGroup 6 0x24a071c0e3012502ce05980928043008407c401f803e049a094c01f02513f7e51690a515353ee65008a050b5e28427d8ca11145a30c454d4e2183ee09a4135868d00b103a65448e2115ba357c57186cb0d863ec47dc856712522e4476780e90126312c89e8d8b074238327dcce211f621b0c6af8ae115ba1ab49378acf15c63ee429d841d153635fe6bf8c909f732b3c2b4935115363ee44824fb18d86357c5718fdf1f622b3a7efc6c31abe2b8c7108add18961b0c93786cb03722aac5708ac513e226e44b981630d5a0e849658a110e5e330c47f890511fa17942f1881119d21dcc37f82d51ece2bd42d68b0905160a348678a4706ca3f7a965c3a11c36362a7d8c72f25e623f2710cadd1abe2ae43618ae115c62b14397934f11f9357e36180e71abe3ec41138e2115ba2b145558ab924de177c786892318aa46dc54d9297151138866a88db30eb24b2c5538aa51c422a7a9a7c7731ca14bce3b986d79c4a1b5a7d8cd5f044e039c34586c317a63ec2964d2c91555357e073868b164e039c6af857d1b65357e48586c30ab2357c934c94d1581357e6af85a90c79357e55d8ac91522069c557463d95822afc5478fab1559039e9348a890d864bcc93480e70d5a18f489c8d5f0bbe3a0651d808114d1357e8a48d5f1d0149a636192f301ce3b3448592690c7b15ac29d863d0e8149a64a2927724d2465a979c0e70d8644f407392f3269d4db62d78abea5e7039c361914d044e4bcc2d7888b940a162c44552f38d5a039c06a85af14420d84979473b8eb21cea96cca2125b22afa9a7ca3b267b16bc51b532f954e16bc560530f94fa147453c52fb97862a3a979ca3b1aae29a2971c9fd14320d6c52552dfa58629f2958c2751459039e36580e71366039c36586c3267a18fc2be87630e794a862e98abe9daf3b5c51140e78d961b2436186ad0c7e023439e864301ce461e3ac822681cf1cf47d887632542039c2accae115722b7456281a71535039e958873d0ec64a843a0858b1f624a048c385591f0a039c07d832906fe1d1c48a8c5514fa39fc53d5187a30e4b2e2d78a7ca58f29d452f8ab9145a329c5084b3787b22cdc1e952a599862b72625d26f18954a767f48f62a4ff3ccc3bd526b8e5e330c47f88fd0bb22f8c3b98fb31af9382e36a8acf222a382a82ccacf222a2b749378e0b95722a6c705905918dd49a65318a6b1f56299a6b3cfb305b2359a924cd7f1f6934d669a879aa48f4a04921cfa1065148a628d8b74a07306ec2c486148ef71dec00c4ec78b463b1c24845318e4a14c43194b378586428248dc35d120a23f405788cf16022cec59b8c7702121c94393891b1d6a363c3cf4c3d94b6175c4e88adf0e5e23f43b98c3d01f6274456f872f11fa2cec2fc8545269d39d604a88c69c5725a467f49d1a4522b0455385af15c124b63ac8bda825703c44b4906f025615e4496841f121a40e4195412b9cea1614662819513a238ac0955229950a3b345608ae1129b16a456545798af21fc21dac5791c4e2bac914894d076948a62bc8aeb08a2389c0d092b4a40f42ec1d8866b164a0d2485650cf872e0f3a1dad0cf0ab60ed20e0c0f1038145ae2b5916aa3232eac1e18d3ea2b729542eb8a50a28f16146c150fd889e199287dc6dd231143de5088aab1536291c5168eb915ad1eee3dd813e90f30bec43c48f1886623c45e14e859d0a27d2877ca210a3a2872709c1031c2522ee45d8a38818f031c049411f884e4cda022c11f008942660dd875b07b1421634286cca08b41144a28a16a0a71c741e4871892031cbc4808af2a08b284c1b28dbb1b6e41143ad9052a08b284c82290538102285a822c9f5037640fc82280190f7b0ec408c83d307ae0a7c829858912d21ef40a3505383763ca484c5045945a06ec284861d0afe09d613a8a1ca07f0b9c87b4ff79086230443d8b35062f0c5c29c4fd78376162430e4fcb8c4e22540e7865a803b00745004ca7820a0d6c6538c9c96cf1bbc85e42a197ea01642c887590402231c13882a116cd3ec63a0873d0ae21d8a5b3c20116cd3e96011927e9f43039c0494ba197424afa7cdc0fb035138862c385711516069c54e49718eb21cf2179c3d307b20b0c17943ed89c2067c00c40dd827e050405a80dc857f1c6438d850907da0afc35544e389c619ac70191331c411ba637386e90031167e60d88ff10222e6406a83650d663e6c5cf859f0e5225c27cdc0d506ca3b7c3188ffd064605d44a84f31832e06541a94ef78b0e1d8a775c61f0c46088a759c1050ff10fee3b483fb161136b63778dac9d4303bc29e4e758b0a03c40a64e65813602741db4e59952e2a6c54982431529394636a8f0c9c7b03a40494e1585f24b1a6bec5db25f51b5e36b8adc8d4b35f455045598c8a4a041008dfd1f0a1d0409480930ab21a941f84dfd9f0a02640ce92689347268c53f8579140e19c412088150de6358452a906906b640045354d618af215ac7ff86710e72490c7f8926b1f0a024c10186410ab20fc40df8d61069637ae84783d6837f05e40df4d61893642f24d1c67108b209044b488cd1ca229fc39f8d6114aa0f144d1820f069e0d2c69890bd064e0ca40fd864122f6112c4cb855c934719c49218ac91ca2197431f8427134607ec320926b01260fc42ae849b0be9268e7f889a32235358656488cd19661c9c6b0835b140e) (q (ReplayFast.packedGroup 6 0x1cf2985c6891ded4b9628592b7883612326cccd9915393bde39e8ef70e814ad60909370a513107472944e39c3e138a91ac94511f13ea627092b499ff1b24365908d248517463948fa88903161c2e8429fa4fa06ec1eb83d321fe0a7c03b817d0c3a33fc2408968a3871d644a2510fa78a1c0a837c7591aa140a608180ff15ed1c2638492e5088642f48d5834b069a4df400c5017859600627e1c2db0d6e323a7b7c4271b092e4e5e88b99172618da714c8c116361dcc48b8c3f0b7a3df26d1c4030a3617042e18da3122a23149e5937f0f1d368e28d91e71ef21e6c9e58df50bd2236248cc917123233a445a8c8f05b63e02422c5cf1e9621120e0c58520de0702656c6710c8931fe2b8856b1d8930f61c58f6f10991e163c28ab5178f2d0c71484e127551e1656089d115be0cc42918bc712d230f4565872f037615fc3c288fc978f274456f8a970a462f1c4918da315b234fc1d08e5c978f31542a8854f01f62f648874b79a17a0064928822d24792d8e3408baa962b04748048e2918a217b400c49ef81b6002c94447e79ca232b460146058d02313a2adc6db0bc61e721d9c105084e0bde7e19034852f30c45e390a484f7105c32542358d6618d2105c7e70aee046c5b1855c813f09ec3554033846a24b47aa8929013e0fac2118073006645ec4b291c3215e4c2c11a93d0813f24b411a89291eaa3d5c14b87590ae240a42b082f70bda17bc03980710032418c36884230046082c04f8c6b22cd027e02c83b3045a09a404f82c50d550ece5bc869885ef27bc019915c846b15c439f8571172224b402c8235205215842f685ef0c0a006449490630e820bdc34c82392356445c33642f7845a405c161826903fa07d403b841301f108d62b887410ae214ec2b88f87125a3f141f58075096e24a40498b150bda17bc2ad8455256e19fc17b83b304692c562b88b911f0e2cbc91a8b14925b15c49e487f11259004e63f8012925b24b441853c9a79a4f3c49693c90cfe459a9e8c8f9227a020469a53cf8ae21d029e6c5711b664f265ed8759253b467c47c51df8b6a1e4a8a8c0770c2612dc29d511785a245425dec1b3003121e630f8403177a21e2677c20f19dd34d651f8a430d5e34d48ef9117253a3e1c4a2529d948634d451f86af23be40bc50989c3130a24fc5228945253a28ec49987311b723a4c8ea529d942625a494e87311b7234148ea529d9386261449f89331475445e51f86af1386261449f9117148a1cbc4a288ff0ace15bc2b98bd1173228dc51a89f717da479c9e48b22a22f15ac2b8929d147934d648a8c291a6a1cbc5228571128934d648a8c29142640bc69a8a450e6236e488b894523aa49c608e8d050fce25a269ac9451f0e28ca26fd19711f244f493886af010224fc4c289c31472251426f8f6b23be1d1c7c38ecd0712162c2c38a3713ee28d428d85c10806479c2478df52796248c7d98d34a797231443f86330a724f260668b7089bf23e48cb9271010228e45098915121e231462a87731f66467c4e18985127e3e1c766858b0b0e28dc4fb8a350a3617049bf8da91fba137a9e3c67f189d4f1648e8f0ca787173484553c187e63d522f0c5230bc2040c2a84da180aa4d0c28885891b4212341f580e323ca05329dfc5ed21ad40262f790088577196c15d8656a77b1d5c6f653bb8ad6343a9dcc0e5029932a62bb8055260632a40d78e271376006219bc337112940ee3ad82ef0a2240ea621c3a1188639fa9dbc16f02810d261a4866ca76b19ec1188668a7671ccc4178f0c9827025c946834d1c1a049407c80190896104c6094ba9a11a03b45d483d29cfb1d6c4798e7d11e60064173871aa76307d445f4b258ac2157408d8b24822f113c2288116a75f04745ec53ad8b123ca27f2c5e91fc94eae85e8e1aa7531d6c84683d307a206e41768076a74f24544878c290ee61ccc3a78ac30ba62b329d2c56708a215729d1c78f0f5e07b431d4df398b61b7c6f953a1a01e0d2a905c06d095e129c1fd8e612415379e20187251f5a2fb40f681e51c82379a9cfcd1703553bb651888f914e629243c08eeca73b0d6417c8d4697171b7c5c54d8785f20d641c68d86a73706ec3ad8c0c8a6f18bc29b5399831e1d3a9cbc7570a954e562be85d0968b15f45a253938cee2d82427c84f02550f2e48991470b0a37b47f5890d12d20a8c8378cc500ee0f2c897539186960d3c0ce904ea71f08dc9c6c34b069e4e2e0ce8128a713075c102488581fe033429c88850279377e3ac8dde981f179c60748f991f24e1a8ccd19914d123e65308ecd14d623e453a4b3f8d062cfa709cc55119a153c2aa8c57017e384a9c3ca6914ca46662d78a748ca71c9c329834281eb03d404d84d723314e160f2937708514e0e0dd83d6a7031dcc6c6537f8d6607a474140139fea3cf41168012a3c72cb41cb91e2a6fb08dc0224b0ba3ee0284585537b8cea11cc69f537985fe034418f53778e4a1ca472443fb9d3e18d431981e507f53f567f48fd523ad328e224856f19454dd685e8cfc8d4f07dc11586a70c8d4dce02293718246031a9b7c57f0a7a3b3c072534f81ea13542f6855ca5e7109c965c5cd0ab93cf62b98e2691e3187c4784e45959e13e45704d6196fe35820afc52f1c89049e396805a81d70c0479e409381d6024a091c15f012503e6091809281c3038404940e581ca) (ReplayFast.packedGroup 6 0x1fec6f485af01b514565f1838502e63fa4257802b016220a417d845b08521ddc3cb87c90f5a1fec4f78ccf0b5e3732205c10b070a204468a827515be0d94506835914b62a1417d83210192102c085932e881714f42c1856d0afe0ad68888784821709d4058882910222f8c1c282fb1fd2344c35684af0d5e102c297918b0b6a042c68a83210056032458487770f2e1eb43fd89ef06ca04c41b089b515aa32dc5158515278a2a6455b8523091e3c8c3fc410ba31620a45f186f31a263fa425780b10b6a00b43cb87fb056a16743ee82fb112a0004085518b881614bc5f18fe9095e344c05888110616462c9e4802d263e09041b189451e6a17e4784531fa3164f245f18fe90d5e344c41493cca31709d4561440b97c602c413a93cf12de1bcc55491e70fe61f0c2e1840b070a3fa4414881105f600048c5931f06414f3e2058be30de63fa43578d1310524f2400093cda31605a48af82b5038e38643fb518b805a2f8c7f486af070a12bc68980b110520bec3bb879712c21f243ee87fb112a07c415a80c3038e462a6e6cbe30b863fa441482fb0a66034444a815d031637329e4cbe3070a3fa42578d13016220a440882fb1a2a0c841b2802b02e61ddc3cb87c90f5a1fec4f7931f8a66034444a8dcd1bd30e941d38de9263d37368eb911f1b9a37a2205cbe3070a09d43798fe9095e344c058882910220bec2d785b50816254c4cc87770f2e1e4c3d687fb000238c468a832106ca27ba718cbe30b6a3fa425780b110520bec71893c8a7973bf48eb42b5870a0bec1bc915f056a3bf29e4c96111294f16494840aa6db0f4487f839ea5a72a8c934c5af157940662b9901895ef26d44b78af6a1631a1c7c64b978d0e2e5a718c59d1aee071c8af4961852642c4085427592c238c4934827512c215f45f18a851fd21abc5408db3010149a64b082750eaa302a718cecd04e9258613a8811070a25847188a7f0eae49a456392d31a2a4db46938a22a6db0d846f68a06a5a7077c0f592d3144549a64b08e3103a629fa718c9611c6216a4877c1d314f938c62d48abd17c63fa425785bf0b52258413a80b108b6256c53e87970eee1d5c3fd87ad1c62077c0f592d3144138c6297882910220e1417d8d15064227bc1b08d27144125865f1896122da49a26e6c08502b925865f183851fd212bc35682750a5e02c440882fb1b9a2584564895f158e2b2c4858d1304922a443458b270c8e2abc0ef832102e6069c78449619b9a09d42d48961121609243458b270c79373613a8dcd0b522af42d48ac104ea0e144088be31fd21ab4338864703be34545f482fb064200ac48585bf0b5212bc29780b11052344c7bd87770fe61eb44f7836106ae19c465684171c06294c1188a209b9b2f8c7f486ad10220e1456386710c8e3f9c0ef8a071a2a0d841ab8a23188e295229aca010a6a0d8450e4275906209d41134535870a0bec18e8b39061624bc71891ba84eb2f8c13a85350eb2152c877916d1b9a4c3e2d78aa6a1df16bc55145358eb220445f1853524fa152c33b8abd22da2b0229aca9f070a0bec50288df17ea288213ac811070a0bec13a8535153e2af453e82270eb2469450288df1aa2288229ac275061616bc53c8aa303a64534837822684eb09d414fd36d154909d61c282fb0486187c44a84d9261e09d454f8ac1053e43bc63f8ed0853f20445e881eb0a6a0c8213ac51d154e1d5c28e84d9105220441c282fb0616089c2ce8c7f06f23b441d091bb04ea0a7c68a8361140102c605889cea5a73b4434882ef0b0a160496940b1816227b474489d51d9a30464f085a913b902c6408838505f63044064806100ba01ec03e805f00f202c4966832103ca25dc498882917c63fa4316889513ba16746bb937d8fee333a608c81100c2017403d807d00be01e405892cd249a270405380a905f627742d489e126fa0d641b289c7139e26f460889d90a46225430f89e7219227a49bfc6af17194df65f189dd0b522784408806100ba01ec03e805f00f202c49668e8913aa0bec59c937d112a148c49489d8a6fb18b47f453718cf63e32058c0b113b94c2e3568fe881632f8c0588fe896df2e1c92540b19d12275435685a913c22dbc058930b139d02c674489d501620fcc20e8731267f2414643876aa61727a4053807d00f601e4030805d0152017c1b1835906ca27044e389bd0afe4dec71686d5221e2c544ec4b6f96de0d8c1ac83651382271c4e789bd0d0e0bbc3ad93831b4a42f25b7ce8913aa339c4e980a300fa01ec03c806100ba017c408838505f62ce418e80b103be03241f98e67125238b44ec873108662dba744c5af13b9042e316810a87bf0f7c74440179fea005c70d52af884e341a939c75917e9490e1c18cce9dd30a448c0878f06ce2c1c42880ff1dd234325c6c72f171a1c12419c623060e210a11ac1eb06c620cc11a828d16e24aba8d0d1ab23420d320b6c16d02e2050277bc2a302fa01da712ce2519fe19f477b4e2599fe11bc8b34dff84862b1267fd273044d098e8e082630e12174c7128243157d25fe85e935c8e132b042e98aca88df4c2c9b880e78d124a0423780e70c8e1914101924288df1a249408be70e1225fc221846f19fe4cfa384c6891eee080c4b88be726fa4cfc384847509721bbc6ff537d8d124a04921c41b082242349218076a6e34c2c47c86892386))) (q (q (ReplayFast.packedGroup 6 0x3282004c57b1e51001e0048285000e20441858dbb049214543e14009800e090400485b514f900265f180071fd20e1425780db052600b4058882905f61ddc4b087c9112a062c1d389910e0e002400593248317036c41491d7223e071c0c5428584ea001c543418b8b3a00220aece910ccd020e284903c800f042c003808301b600b4058882917c63fa414984af02ba062c8eb81c71e9e2f8c7f484af01b60a4c01680b10f2609d44da82fb12c238c400488948317036c0168be31fd20e1425782930162020c003815d0eee208c3d68275025a204417d83a300b625841b6831d112a14cc918415d84ea042c56f8829070a0bec18581630b7e05a456683790eb606ec1d0918c800f020c4148811070a0bec1858285000e16fc2da81691e6a14541bc904507420bbc3c28aba800f2f8c7f48385095e036c149802d016220a417d87770f2e1f243fd840b049209044b08895000e1c1c004800b038e0ddc1bd83a702b9002606d8be31fd20a4c1c284af016200b43cb87fb0eee1f2441482fb199e030c0ae808503164f2a003c00700fe00244d285a92659102e06d802d17c63fa4257829301621ddc3e4878f050a020c41482fb061617e43ad81bb0a2a25843ba8895208a30341d091d7223e071c061859d1e12057403f8e40850b042c4d880010e0e2b02041c10b04ea20441c282fb01062b7c4d88a0d00021c1c1b28cc10815020e0418285049209043d485a9134a1c1a3d4c385044e14bc4088a0506ca102e0f08be31fd20e1425780db052600b408580b11052204417d83651b121ddc3cb8f091e721f243fd8c1b03ca333c47e815d05131dcc66a428584ea32dc041c0db04ea02c41c282fb0f52020c507881111be0d840f08d890f8e07ac56a81e7136a17e401681df1b7a3c2466e8e6b15b5020e13a87a9141e020c205830b14560a2452e835705090a263ad8288850b1ea413a8a0f10220e1417d831d01aa07846c489b50bf2036c01680b11052297469e83a323ae071c14288210f263c243ed876d0b3a07c43108894904309d43d487c78b662b0a3d4c0830816204428a87a90f873cd43ba47a98eb60c2c8bb828920891dd617d80b101b600b45f183851fd212bc4b0889505261e5c3fd85f91052204418e85331e121c1c2ce8009199d145606d8be31fd20a4c257802d021602c44088774810717e406d802d021602c44088be30a2a3fa4257829301061dd692683631e6a3ce2041c08312fa2814383c0db17c63fa414984af005a02c471891de8107036c5f18fe905260e14257802d0162204417d8365198236243838f090f26020c718451581b600b413a80b110522f441c282fb136a283c561851514561a1c349867b15aa2a6456d81ed03ca337430f8895191a35dc6f7937c8a2b09d406d8ac3016220441c282fb06c236240f085b3136a00b40f58dbd15aa19bc66e8ada88171d6c284840b0bf2145413a809b01b600b408580b117c63fa435684af05262b0c2da8f390dd207ac38f82ef1455145625f80db005a042c0588be31fd212bc14985150a5e1c1c4be8a050b6a3ce43c981eb1c611c1e06d8be31fd20a4c1c284af005a09d4058881105f60d946c487311e1224146e388cf074e016c6fa83a512c23e7c4c0867b1c59145606d8be31fd20a4c1c284af005a02c440882fb1f720d946608d890e62266454f8df51b8d102e284875b17c63fa435686e70e310b960a3814b0b1225a215fc1bb02610a2617790bd07ae4db40d9903b0032054e02c82e4826314246d287211b4e1c1a06dc81105f60e14190802b021602c45f18fe9095e05cc098862b1e72204417d838506422f8c0b98fe91a2a09d441482891e4a0dec0c580b701b616bc967815d0f8e20840a983a30ee9054e40882fb070a2f8c4148f2501b64b3c297840b1a2a0c2c1b190451f7214bc1d08153273620c20a9c52f044d036e40882fb070a0c844148be31fd20a241bd80b702a63c940c583a1026205cc356840b01923454185851506c60d641b2904501b61e9c3e1815d0b520afc52a8a4b273645da15fc2bf140229e49cd82268f0b1d6c9c142bf8d0e191c32281f7082e031c8f28045140e27f4374875b057d145640882fb070a0c844148be31fd20a241bd80b71e4a05cc68a827515520e8c28a80db0f52207c3bac05b06d914562058be31fd21ab4098827519ce0bec4148f25150e0e8c52e83a510220e14190828906f602dc0a9818b0a2a032468a80b1025a0d8402c8a2b172e1a1c86481f70c8a0b9456d8417112a189c3128af7018e12fc02280188a2b04c440882fb070a0c845f181731fd234540858275016220a429980bb0a2a0a24792837b031616740ae87c70f56036c1b28ac28a2b18ac0b984af00563ce2098c81105f60e141908be302e63fa4257840b019200ac68a8275016220a428a853301761dd406d836506ae04c41b089b515aa2aa452e8a2b08b6432456d878506f237d436f8cb7125225723c2c59d15851dd65f183851fd212bc058882905f61e9c3d687c30eee0a24792837b074e16740ae451590220bec1c2832117c605cc7f484af0056345413a80b1112a14541b280cb136a2b545b8920e8a2b0bec44a8be31fd220441c2832102e612bc205802b1a2a042c13a80b110520c2c28a8ad513523ce41b1915305123c9482290c906f62b4405b86270c4a1dc43ba87c90f5a) (ReplayFast.packedGroup 6 0x1dc07d91e50a16103495784848107020c4ec878513da029405480e713c2175c65c860081cf1e144f6812b06ce26f40738083139e1cbc4828c87249616240dd8ce902723ca44f4413980f201ec02f807d00ba01840738e2d014e02a43e140838f0a27b40958367137a273c1ae89c700f201ec02f807d00ba01840738e2d1c364eac1d089f10e5e23f43b9874f0e9a173436a8c1113d215cc041412b825626f403c807b00be01f402e806101ce38b405380a30f0a27b44f88731120a2fec12c8219138e083c4838c2d0e2e077c05289cb0816270c1a780fb18ca04e2095c07900f6017c03e805d00c2039c71680a701461e144f68731120a2fec12c8219138e083c0958ff513b104ae3c289ed10ca039c39888fd0ee604ac3a785cd139e241464385450bae07cc4f0412b80f201ec02f807d00ba01840738e2d014e028c3c289ed0e6224145fd82590256195410c89c7041e23f459d83a10e9243644ec8cd306a104ae073878513da21943988905190e1e742e683530a8a366c4f0812b137a273c0f9c75b10fa492a095c07900f6017c03e805d00c2039c716878513da21944f88731120a233c1a991e10f3a029c0518bfb04b2084c4838c2d0e2e1bcc4bb80a5126204ac09f80b50a9a1d9432b87d711aa187c35e81f30632364a1a9c07900f6017c03e805d00c2039c716878513da1cc447e87730e9a0e8405380a3120a2fec12c8219138e083c4ec90d9137a01e403d805f00fa017403080e71c5a029c051878513da1cc44828bfb04b208644e3820f120e30b4052813f01f60d4a432c07900f6017c03e805d00c2039c716878513da27a4411c6d511923ed23f7c0fb26091e164f887ef13b21e144f480e700f201ec02f807d00ba018471680a701521b5488789dc8fdf30445bf89ce8f871b5438147c181aa228a3c2c9cf0eae01e403d805f00fa017403080e71c5a1cf4687868f13a631fc4ec92190866216c59d87c08413103c29d412b86ce30dc05180a506ce0502073c9f1048204ac10489cf01ce27b405180a90e5e241447e8ce9190e2cec3c2842708d2274c22489d90f8336144ee47a9814e02a436986e50e0627a23c2c7ed0cca1f044f447018376331212ac0a701524dfa073c0a701524d544b8874113d2083445888b310be33a438286ad0d5e27940738cad07e61daa106c9e12306175c63f89d8841308243d489c2841308241068e6b13c908364e189f1041a083c12a87e90162272a12ac1eb014e028c12a420d82562e02104c9c30256090403e807b00f2018402e805f03be240c3e192cd041208340eb8075054a1c044f486e51a3e19a2380c9f10256029c05486af0f0a27b433386d30e0223943f5c27513951f4e36184b31ca51f0e4e1824112061f0c0ef812b0f0a27b46568e1f0f8f1a8433347c38c8604ac25987a9848202044e5478586c61c5a259c6e50d5612cc82b87ec8e2f1cc45c28e8e825727c40958c1089a330444f8412b93e204ac02f806100f201ec03e805d0f0a4b3412080a3015213444f6836706ba0d8c4e789bd138e270c83f87170b1215fc39789d313aa2414201927a8e2f34a40dd87c30d5a1abc4f486790eb61c5c81f8969207a00643e987a923611f0e69480a701521f0c48a891710be33a438289e90cf2208c36389690f521f4a3e1c74706fe243474489d489a3017c030807900f601f402e8785259a029c05486770cfa27a4357870511ce217c268814593a615f4912412b92ba27b433b89e900be018403c807b00fa01743c292cd048204ac7d787eb11ce05144f8412b92ba27b433b89e900be018403c807b00fa01743c292cd014e028c054812b041e09643f588e706eb0dd44f8412b92ba27b433e89d30cee27a405180a902561fbc3f58b6b11ce11a421387c68f831b4c7da412b92ba27b402f806100f201ec03e805d0f0a4b34120812b1d1d051605380a906e904ae33e81df0cee27a419589d303be051405380a3014a02a406487c10ed611a42018631084e2754336812b0da626f43808b1302811f0606480a3014a21744328b990f8205044de80f113aa100c3e1414581460294054832706960d3c0ce832b01f642e4213846910ca1f0409f89bd139e0514698873e92bb017c030807900f601f402e8785259a029c0518731120a2fec6438259041e208c46fc82113d1208e05180a90dca19e43368f2d13a5208605380a926fe27c23edc44f0cda157485f85608f8714e428e89dc8f0b1e1433789e90ce227b405380a30f86270c1b18735120a33a45fd8259041e1f1e7838fb48f8719c433989d30cde1f1c33889ed06ce1f0c4de47c793d227b405380a301521cd44828ce917f6321c747846b03be0fcc630864a8f871e1433889ed06ba273c4e3863f1a5242e4330823704721ea400c832b0652080c8468281092e1aaa3d4c661046e08e4071801909361aac74b81d900ea446a3c2c663084e19cc4e9866f0ce227b43c289dd06ce0d744de89c7069e3fd41a580fb13b20e843fc478593d227b405380a301521cd44828ce917f6321c3828e8f08ca1ab474347758e9a1d2c0c987750f0a2bd44ee8f0d13b11e164d08f0d13391dd62f385e315591c1e7b382dc8b3b2b146c28ab88a2b1d1c599853107120e1c41991808817001c1b18b5486f73d6c1098c57099a10e2142c007191109266138076838f464c367418ba336)) (q (ReplayFast.packedGroup 6 0x27a2052c9e1011a27b403c807b00be01f402e8061014638b404189c1014e090c36a89e5165236cc4e9820d11d238ba051c08313820b144ec80a313c209841d08d3f03e6271a051c08d13da020c4e080a313864d544f4867f0e820b144f880a700fa01ec03c806100ba02a402f858b0b0e15f415092cd0d5e051447687048147020c4e0808d13da19fc05189c71b0608c45fa80a50b161d642c3875500b22eac12a82f4814b02344f680831382360c4f8820d0fd622ba051c2c513b227c404189c1011a27b433f80a3014a273c1a99147168a360c4de820d020a0d5c3dd88b086a727544ee85af13e10b1604689ed0106270433f82c513c22f4c4e742c593e2020c4e0808d13da19fc5938f1084c302940548261187630fa12ac2c5278d082e3ad83d50e4206cc09c412b8892082a058c8ff11fa2f8c3b9874717d61d32046c08d0e6604ac10780b1138e023447e8b012002272a095c08d01062704053807d00f601e4030805d0152017c09582550cf619d44f492cd0e622414674837484ab09540958667120a33a43d4812a83e70e8c4e541398a120062095c07900f6017c03e805d00c238b40f9835313d2023439b8905190e241c61688fd0ee604e409589e10106270403e807b00f2018402e805f139e1d6c26883a117ca1d343698f8d0d8613c496644d189a204ac4f0808313824e6c177805904dd07ce03c807b00be01f402e80611c5a0d4c4f484d113a602a4051808d0e6e24146438469084e241c61688fd0ee604e44ec812b13c2020c4e080a50d0e4b340f984f113aa17342b3856101f61d3c09f89cf07424e6c4de413989a2274c2a2808d0106270405180a90e662414643924b08d2109c335867b13d23c1c924412b827213444e9808d014602a43998905190e3cb4268812b0b9a02343998905190e241c616876b07e615344ea85a513b915364ec808d014602942ae856d0a823cac4de44f193b213444e9808d0146029405481f308d22754213855d0ada1fbc2b244d189e227a426886d32491134604189c109a2279c340866689e3020c4e084d113ce1a045c044d1939e272c04189c1014a02a44f884d113d21a4c12a890709e222d43ad89e10f461802278c08313820bbc05889c700fa01ec03c806100ba017c47f88fd17a2001c3b989c3169a09ac96681df16661ab47c686d315f9134604680831382029c054873111fe24140038ce913861c1435686af18022792206c00716a90f7602a81bb127a3eec0cf8fc686a7023441141ef81de42a209cc2610257023463940e783761624346893d00aa3674948811925ca01dc0be9349003214144dd90388163039c4e189f1139602340588b5481cf020c4e080a300fa01ec03c806100ba02a402f80e7139e044c4e98255120a321c23583f302564b340f98ffb13a904ae05180831382039c4e7811313a609544828c87015211ac088c3f31019039e04189c1011a028c05289bd027226f41858331011a028c03c80a500ba04ac4e980e703e6151439a8907185a050409f80dd016a4174088412b937a0cc404680a300fa01ec03c8061014a017402f845902560f74716873506a623fc482890713b22f444678c2d028204fc05a81ee87bb020c4e08379846234fc340900e86a70c2c0468083014601ec03080a500ba1cd430f88ff120a241c5e888cf185a050406e80c90f4e1eb419587df1096077c31b8407001e10d41108c56825704ac4f089bd011a028c052825511fe24144838bd1119e30b445a8141027e03340f789d91bb209862e789dc83df01e403d805f00fa01740308083138203ec5ec8e2d06160cc44bb89310a8a04441a787b10f6a083c3ec8e9f10ae315c21c800f07ba07bc31b4255811a1cca0f9c08d014602a420192f70e6904ae4de80831382023405180a5025604e64f28aef019230ca095c82113d204e44e740e7937a023404189c1014602940738bd901f630dc09f408d89a2020c4e0808d138e0d641af89c3137a273c0dd812b05de1d6c9cd909907420dfc846850f13e218642e681a12526430c1dc412b810627044f4807d00f601e4030805d00be492436a89e704c227c446382552599023604689bd06ca270c4e7812b027249244f441398256020c4e081390e5e05363ad88fd0ee61d341d08c0d03661ba209cc75b010627044f882ef02561cbc47f88fd17c61dcc3a683a127520f44287837f269a1c7a095c083138204ac4f486d3004e274c051807d00f601e4030805d0152017c3978905190e1dac23483f3084e4ed4925880d259a100c278412b990204aa046c08d13d21cbc4828ce9190e3ed4095c6d30106270405180a90daa279c118866d189e109c340846913a5023604689c3139e020c4e0807d00f601e4030805d00be0bbc3ad939b21320e8485e837f13960afc17d86870cf61cbc9668e2d13ba23fc47e861f10521dcc26383790b421d3a046c0831382004c8ce808d025627948358083138219d4073cb6f0e5d023604189c1233a039c064801313b2275428d807d00f601e4030805d00be162402a8b9f07e6023496681390d26237a09cc05f00c201e403d807d00ba020c4e0858900aa02349668da111bd023634692e50402023432640e793aa020c4e0801313b201f403d807900c2017402f8aef259a04ac073832a825727544e9872f08064cfa073c1fd03ea162402a81b7029a) (ReplayFast.packedGroup 6 0x14ea106c731028b23fc003898c81b726c405389b5007a010406d80a9933a1cbc47e8b3b0151036e4c88995028a26943ad82e30ace036c0d982058bde185a06dc995028a269410280db0031081617180a3135a05fe2f693a481b7028c4d6899501b605144d289911cfa23cc1718567007601048ab84e90a1e14ec1f98fc508ca3d0c64384d0828b029c4da872f11fa2cec0a2899d007601044828c8708d213a423383f317f608140bf820d13020b8c05389b5007a14ec2a0856d019230c44be420581461b944d6417f9322029c4da803f00761c6438e82d507860bbc4c0833904b1036e4ca80a3135a00ec020866f1cce19141f9864d134a15d4479817f01b613a470e8463129e216c4ce8b3b0289036e17180a3135a19bc32284171cce229c4c880db0e3a173c1778077248e08122bac64d05c6028c4d6866f0c8a105c73388a71322036c0bf8587130a15d45ee458783be2644171817f0b0e26040ff80770aeb06b409140db814626b41718e6703be229c4dc8991014e26d48468985131a036c4a288ff0e66306c2ba464d814626b433782e30c8a105c73381df114e26e44c880a7136a39f40d9864d00ee05fc71e8123213a42344be8985131a306c06d88fe82ff077c0fb81fb1302161c4c241239c7a048c0bf4587814e161c4da464d932206cc3ad82ed05460f622bac57512f9173e05389b503be028c4d6866f256607fc4c289810b0f0d8c05389b5007e00ec5ab4575814626b433d80a7136a15d44c48359130a08048f145758cf608c4761847321a223ca2abcd290a9b23cc85144f1a56643b21e4cc4917bd0b8e4dc82e313410dd63bb8f8e85c716bc4cc4255814e0b8c4da420d814e26d405189ad0cf61a0412a89b083e71a0422485771649029e05189ad014e265433e89910e76269405189ad014e265448981f2828b00f402085d70aa9029e0a2899d014e177c4d040a7814e08344d28ecd132108360208145133a00f42aa888d190e083422c8de2841b028c4d693551361029e0a2899d007601044cc820d1352100c79780a6841b0dd44be80a3135a19c44c8927d04190dd60a2899d1332146c22c803b008226441e489a90806119c1ba885a879304b40a280a3135a19c44b8859117cd0dd659d8f9c828b05142b8856b041b26940f9c9990b4a26820a2c1450e7d029606a8b5c814707cc106803f0082028c30f89a906ea197436a8ef31361028e0f9820d014626747cf88cb11a62f443c18375079213c44c080a51f6e0d843a1897c89e33e7c1ba89a911a22dac0f9820d014626745d28995014626740f9820d0076010427843c99f3e0dd44d488d116d6028c4ce81f3041a00ec02083c9174a2654278cbe11d5226621e4c1f3130a3e7c1ba89a911962f44469820d0146267432789810792262439f84f117c215d40ef8999166a26521e4c20d014626740f98bdb12fa206c01f803d06b615321bac8d310361e0c051899d03e60834327803f007600f41ba89851aa226041e4825703be13c44c4854d86860c0447c44f197b62f847f843c9841a028c4ce81f317b625f46a8898106b61cf439f899113121a0c6b0437591a230b41ba899903e60834051899d007600f45ed8d5112fa260406a91d086eb07cc10680a31e3d07ce0f989b485c7116412ac72f170e378a0f9c2551362354c0f9425584aa262401f804106ea0d641ae89851322260415082e286eb0dd41e4898086eb010401f8c6d135209544c4803d179a27cc1ba898489a3262401f803d102e40d44c6425589a2028c4ce82550a9a269427883a11c3515362f68f3c89e31cbc47e877317be2682268c2550146267470d90bd13210f562f7928e84ab25f412a898106ce0f26106803f0076010439a890517f6321c467825903e6315c32e82d5136226a436986c30e361c7c3428995058b13a4234425592fa09544c28365007e00ec01e804118da306c4d48905120e321c4678c2d03e604f44d880d50d0e1b0c4cc8ce7058a265212ac2550e5d0dd6150899084ab00fc0208905119e07cc4d889910542095219cc36706ba3d22106c339041a241446781f285c70b8c4d44353a10a423219cc991136226e43ad82f59dc22692162c6fb08cd0a8659e82618d0e08041cb8b2c84ab315c4d4420d828a1cbc4da41f3807e01048d3414593723b844d287591321028e4d08523028a193c01f803b007a010405189b51372177c2ab888d190e233c62b865d13521b4c6af864507e61b544d885a9134a1d5438c84e90a2211944ca4145828a26a430f92ab0a4626820a2c0a3136a1a0c4d8803f007a010436a865d11a2223c054c9a10a46177c2ab40a78a8a3952052c0a5136226a44c08cbd0d5e26e2052c9a90c3e1a3c348899513023edc1b081eb13222cd43ab8ee28147268429188871f39023639a8c9f1f39020e02e8b3b1cf6041c3b992290e9e172419c8fbc80fb373c51e407b9f162ae203ccafd22b61d2a030c3c904de09c4115906c80bf19241f58b2a80bb27744f8805d0b52278202ec9f1011a27b402e857d1ea1017604689ed0106270402f805d139d017e4f48ed1139d017605289d900f201ec02f807d00ba01840518e2d011a27b404189c1252e069c4e940a5939e02344f6807900f6017c03e805d00c2028c7168083138227c4052857120de3b44966824313d102964f88083138202344f680a5258a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20324dac229247920be4178afc936326cc36549ad81e6496403b49a9929e23cc8138018934b160c2a149a19572159c567499d813a42f45d141e783ce0e2c699499982ea1dc24cac5a30f6a16ac26749919b6e28ac92d8a5c931b49142af4989957e187c54793bd086628144d7888d119e4b1463b8a20930b1c043264515a5f62afa182cd731549020e10c810506b6020c1a183ab07521c9c18183050a29260694b8ed31c4925f635e846492ef100c59a8633052621f24bac5cf08c919463288e7e921310cc10c810506b6318c48488910e4e33e228ac79f12110d1656e807b1cbe473c67d9300810704141ad8344807700ec041405d80ba14524b0c05d15ed257602e8f3892a300ec02e8ee8926701746e8423580ba00ec11a4931807601746f3492b80760174905491b80ba440a48cc03b00ba40a2476c05d274523a601d805d1b01238e02e803b1c51237e02e803b1b45237601d805d1231211601d805d1089235601d805d24d50fee02e803b07f5234e02e8e12907300ec02e883891a3017401d8b0a919300ec02e891a8b3f00ec02e859e8f5f01743d7460780ba181a459c03b00ba35f216bc03b00ba0b5a057c03b00ba02ba018c05d007600c21f0c05d00760f82021c05d0076010a21dc03b00ba10ea451c03b00ba25422c6c03b00ba163243ec05d2301219e02e91e690cb017498648578076320a3c8c05d0f21212e02e8e348d830174360482380ba48e2410c03b24591fbe02e803b1ef918a602e803b0c51175602e803b0ba91fae01d902c89fb00ec27e477980ba00ec3bc44a580ba00ec25247df80ba00ec43347d9807601746f747d780762dc23e1c05d007624ca3ddc05d20ed056e01d805d02b51ed601d8d768f63017401d89748f5300ec02e8b0686e300ec1b8439980ba0e623d3c05d1ef51e8e01d805d1f291e7e02e88dc8e1b0174386479b807601747c0479780763a623cac03b1c811e4e02e8e4c8f1f0174738478580763a7a3c1c03b00ba3c8a3bbc05d007637d23b8c05d1e111db601d805d1dcd1dae01d8cd68ed300ec4db4765807601746ed474380761dc238bc03b0ed11c0601d876c8d7b00ec3b2467d8076017457a464d807601743cf45cf80ba00ec3cd41358076017409a4587807601743ca408b80760174045457580ba1dda268c05d0f2d01be02e806e899f01743c9448380ba2c22232c05d0f1d0f5602e8af88787289c512824314510dd69ad8a7e8673162497e420d869e0d2c598938a82d7148c2ef8ca6817b45f453940a38d26120a046c68124fd00fe0b5808d245e028c01f84490e6223f43b98b0112b24e1a046c16b041a0234054c1bb0aee3ca2046c16b041a15dc2a280a3007e044c0968375211a0ce439888fd1602023405492d5017a47d4703408d8aee18240464339807e083439883390b9a40e21bac20d02d606ec2bb803f0a1618542e68731067323f43b9917285eb06bc08d814a85c7419403b428b81c60956922814a817b017401d873111fe23f43b98b01017a0c0457e8983074601246a384cf0016376a05eca6f14da238c50b404980ba00ec414830115fa260c1d18e07180a351c2678ddb011602f43fd804882d705ac106d22f044d06266c5907282d7028c01f81890eb646740b541898312142c7eb4189a11a2434051803f007a05ae39988fd0ee623fc5f18b9916a605ac8ac8e5d153d05ae5808773180e48a48cc803b00ba34dc1808983180a177c03d879b23ce2b020b3cb3b1602381c73f8a68821709e4053c37706fa059c0c440a3814e48bc6da403f807e0d7452f80a314aa16a452940a98b1206ec19382031ab243b2053ca5f233a293c2d78a52814700fc1ae85890376028c7948a5a814700ec02e803f06ba297c4a1811323a62f04529408d8376185c1ea8fd70bda142c00c908d254d01fe2f685ef0031010673f83331cb900fe9178113256100f60dd93ac8077029c4da899100fe00ec01e803f13120d741af8981022625f201fc03b00fe029c4da8991014626b401f897d06ce260413382310136111c85c403f807a0b8c03f89910b0603c4486908d0832150a01ec03b00fe029c4da80a3135a26141b1835913020de44c4403b93720bd403f82e30af63b54106890517f601044c08fb7130a01fc171803b245e25f201dc041130226a4106890517f600ec01f825703d2077c1718fb7130a01fc2bd85f91322028c4d6812d00ae00f44ce844926d2446a01ec05d041a241c61688ff17a2029c4da82e30a5e00ec01e892b011a04fc09e87250a4605ac8fc8f08808301fc171857b041a241c61688fd1676264405189ad007600f4020868104aa2614089897d172202a44ce8555027e04f42e681a50192356487140a980fe028c65189ac80ff02a44c882e30216261403f89b1028b26cc363410b93720514085420d814e3c0a085c0a7136a1ccc03f89b10216260405189ad014e26d41ac90c91311042e05389b506c6083203fc07f130a029c4da89b90e5e263408588fe84ab029c4da820d841a26e203fc99504aa2694054899105c6028c4d68095130225a403f897d01b715fc380407f80ba029c4da8255007e00ec03f803d125601041b38c3119424294482890717f6321c616825908d204fc14584f502d60dd2054c0a7136a00f402080a9014e26d44ca80db04aa2694171856719020b8c01d8041255a) (q (ReplayFast.packedGroup 6 0xf148d441c183824f044ea46898ad62e4485489cf082e425a163c68915121cec485822683b70b1c0ed423d83ae08f24c0c01f24ba499a1fac3f507a5239e5168a4722aa0d8412b48e38fea19f246fc0d101ae25f246ec9c50d551c2672787090daa4a8246cc44b1a9d0456077811486770d8c19d48ad85be222e268880290171ecc3264507888e141c245433b83d60cea396c0550a020064116826d049115e608c8dae8a0301542808077200e103c136822923ca4ee2136c26d053a09ba280c4190a021232240c75b14f90a2653e81bb158a28840a18ac3153e09d447f88fd17320a24529803f151e25a420185c102ce15cc0a880c90a72170c392851f0a421ea47e74167953e050c5618a8f080628841ae827511fa06ec55684d9173e032417280fb02cd0a2659d8143158629f40dd8a9f207e0a2454789690806341455684d9173e032417280fb0232154400c85cd0a1236aa144c03d14f909d60a1872f1585050e53e872d158215e40e08abb04ea2af44568a9f028628ec5bf8d4d1302136455f8a8f0c3e0cd20a1c72d115a2a7c56081c11576050c5108275157a222c55f86770512120493e880b151e281458d80a586c20292445c8f90e5a2b141c282fb0286288413a8abd115a2a7c56081c115763b4c5478eb706c24694502472d83822aec44589e90e59222e13a8abd0d5e2b12396c1c11576222c0a188dd11f2288431e88d90e59237637981431c491cb655684d90e5923660e08abb16fe29f2396c275157a2a7c54788f9028628844ad848f11be2b122bcc8f903822aec0a18a2104ea2af44ad8a7d0eb22b145988ecd16fe281454f8981155a1364547857915821abc24788df0c7b1b746b3457984ea2af40e08abb14fa15e47668a9f13022a3c2018b7f09b22ab43ac8b31140a050c5108d4d157e187c75e8b9310b915e60e08abb14fa1d640a18a2104ea2af451d81eb0af22b0431e880b16361cb45028361115a2a7c0528edb151d22b60e08ecd15751cb613a8abd056649f494a8a9f0cee2a3c7528abe8c7b2b142bc8ac111f20bec0a18a2104ea2af40f58a7d06fe070455d8b3906420d840648ed31c5628122bcc8f902861bcc04042898286288413a8abd03d612049ca8677151e2a7c93e8a0506c24af465a41c18bf2050c47c894505122b0431e8a9f0bf2050c2bc8a050b0a07022bcca7d04ea2af41448ac515824d5455f81431442187c47c863d153e17e44ad8c2b27762a3c5568d6d009a10cc68487b111c6216c47b8c8d0b7e32143bb88d311b10a260a186f31d0209d455e8ac504862afc31e8a9f12262a3c27c814304ea2af45628243157e1abc31e8a9f0bf228844ad88f90af22ab46b68d790eea1b6c39683cb140a23743cd87a7115a0a242e7472d9f8635147b5457989f209d455e86af028628844ad856b0af22814026872d17c63de42df85bd09061dd429d83f308d6216c42f877311ce335464887558db619f2396c04d09f2217445788e508d232447e18df1084e13349e1879a8c7b14bc2fc82268287050c113863d157e49cc53e463d8286089c5628275157a090c56087551a4d050e0a18a051fce1a445609147157e09d46ff8abc8be7013c3c5864c828717cc55f81431a4e2f8456089ef155917ce5fa8143825a422402c85f302864d5433f8d3f23222eac16192ea8287279c4f690890c7a09d455e8abf22d6050c56245f3a11204b42f9872d155a25967aa89651a391cb62f98a5313da42242a285f904ea2af46b68a7d131218f22f9ca53025a1cb44f6867f164e2ab49a58ac504ea2af49aa8ac10cfe1abc6bc86d30cca17cc47c49ef93da09d455e93630e5927b655d89e998161d6453e472d8e5a2a3c68c8c2093cf1d5c53e491da0c21d32031cb290d16018c02c92828eeb37c448e8fb28e732cf4237c2011b62423213ac46f14fa1d64113846f14fa1d5c13a868b11f21ce40408a3a8e7311bc53e875915761d5c48582750ce218f439c853d01e626e420f8f5484eb29f413a89b317e117ce1d184271ff109d62378a7d0eb22aec3ab890b0e8215ac31e8aad1ada28ec4f488f908de29f43ac8abb158a09d4490874b18461b4c98c8a5288df29f42378ef3158111be2a58abf1aa22884396895b0de611bc54787751bda28147668be115762ab46b684330be61ec442d47758eea279c55f4775951e2b0c6a88a210c9e27bc50289ed0e7a1cfc0e98ac10eea3584529835b11f20c041d192d88eeb074c56086d51ffe2a7c502864f1442256c26c8aad086624245298dfd1f0a413c07d917b0aa60ca44448c55211a2b145f1892311f2127c2e18f791f66120c3ba49ef97b61cfc39e84d9155a162c3418d6d19ca2b024f6cac31aa227a68778e8093cf152c56147d38c9a1f8c1104149836240cc0a446118cde1f4a307c60f0c222cda330c35b162d005674b86ab0cc200524f2c173276d27867538d0b16d219e4375935e92cb41c44b249dd96b219324ecc35b009a11a442d8773160223e44c18de51c0d08fe04d809908aa008c11f49d59cd2216c3b985a90dad274e2af834f069a15840d09022938f23346748c032312271c71749cf81f23e124e5c0931bfa413a0e0cd0f1aba25a40e049c7855a1e424e1c0930a7927060788aee937b4afc94392270a251bd62af90a70de926ee7f7890b00b24a0c6a849b9a026446a4dbc097083e) (ReplayFast.packedGroup 6 0xc7c18e853703960e2c70c84ce8d2b1424287875b242a42345e581970372302434a47538ade1d4a3edce1b15391ec635b8fd30e8d1d8e1b38e728ea7112433c8c95199603e42b0473d940a29a41af80eb07460c0408088e88e7708943f184ce8daf40ec9cd859486df0be41b746918116200a347c50f0a1242f49d4467785de48222f8c8fd16021dcc47f9001042201222e8c45b08c916762d48a7e8b2315c40558a9c8b17310c3a74585836204640a744e3803214242f691ca89af360c8b34335930623e217bcb3d174e106c84642c7904221c20e0cfb311d106662d7814281ef0e243bb40f5833212dc07a401b9d0a286a008c01100361a3c72b401b8036004454480f7252e089a07bc01b1c4a004203dc20f2741004600d8011044e4694544401180362aac0a1851d03820b1c54d8ad71422004452390f701aa311c56e887914e9004600d8227131203dc0ef81c105ee311c51682c70c9e2a6c00d8aab1422050c28e934515ae25cc55c807b271e247c10380c9064a0a0c03888f90a721cec19a8f8310f622042158623016620fc58d87010f4621ac00840f783820bdc6238a2d058e006c54d8143044e2aac508851d268a0c9c1959137183203240be80f704720d3429c873b074221ec213877311d62b9217bc1431536006c5558add058e2b5c9a2851d0c3e2e4c44480ab138a2ae20e0c1c109ae162c17b44d789ae070400d82f70ae2453c03d92c689af006c11384d724e62a2226bc1c1058e006c5558ad715ba187c0a1851d05ee15c455c91cf00f62a2468092c524dd0bde00d82268383070454442d98dba085465842b38f0a19f20e0c01b230e1cfa00dc1c109ae006a0e0ca9b0382138c00d41c185ee297c1638ad703822b7430f82b314222ae416c8a2d0ba2242217bc58505ee2b3a2c2c01b0b0a2ae4271c56b09c516161638ad703822b7430f801b056628444b985450bae16142c08a9b239e342454492c5145a01343d8885b190a234c4918c3f07420d3407d8555111a233c62b820f0695161600d84e39a1e2a2226bcc2b15110b669b0801a8383006c33b8e568037070416c801b04ef19fc593401b95120b640e084d7164e006c85d86630695006e16382b303820b6426b84df0ad6284402b801b153600cc7228ad70aba15840cf8559265203e413b801904721f6a13bca2d009a46c44cb820f07e609dc47344df80ae006c019856b13a604940df84df09c615665b3834889c715ac09284df0aba26cc8d59329003203e44cb84132236423403b829d079d137e85d8e910695135e16382d903820acc02b801b00662a6c7228a2d0ad6284452f913d080e109c4ec44078aba15840cf89808037377c00d42d985b20bde7668a8885b32ae40e082b314222b3c16c8a2d15122fd48448059078a297c0828a5f0cfe23e46c58c231ff2248c213881505ed0f1633f919085b32a240e08ab905b22b8436d86dd0da609041598a11159e0b1c56b8973028617c41e28a5f12262a6c72284070b3a396c21380fb192e48d448f91ed0126126c8559140880f223462a8ce9116221143598f7e878b2ae40a1852304820acc88a8331258d0d16203863685b32b841598a11159e07044b98913153639140a18f0d0a46443c247892705b60b6445a884483832b841598a11058e2b5c4b98add1cbe187c0a18345145a070455c8e510fce248c10b8213119a0f120e0ca891d9a0b1c0e08e590b022a24159834500ae28b456b8ae115ba187c72f8acf0dae248c46688551966300c2138a5f041e2d3c2ae873f024a448c2fa84d71a6225b44bd8329224203e20e0c345145a0acc50882c708b215640198acf1c8a07021e2cc9b23c224640d443b589f601bc43b43458482050c1638ad715c22b7472f897321122a6c2ac8033159e391436b8923124a16ac2d389c685671614159824125523f9c8a38a9b0d220ed452f8345159e1fc452382f9058e2b5c56e861f1cbe2b844b981430dae248c49288c5119a21bc67492792636356c3da8e2f10020b721dac2b3228e2b747f386911bda4aa42c283450ec6279c6948e271f522baa1a2c2b3228e3f9c34892a9058e24b41a242b395120acc2c282c71a1e0f141da83cb09bd0f161598ecd0b0a343c6f682c7224603c4486891f177e34c2159ca2d058e2b5c52f83c515ba086454482b31bda2b3c3ab8ae11806233c49286d6878b213c5448ded238629d2163ca89078a0b1c2718add0b2227545b089e68b2316447668aaa8b23138c4b886831cbe0b1c54d8add20de28b41e291cf00f62ae48db888d18aa233c49187530cba0e8410782190696297a271c67112e24e5c1e28ab9058e2a6c5678591145a138c52f86710286089c7f38a111ad6041444681a9190e1b4c80690dc8b23138c52f867102860f1455c906f159e089c7f389bb1422291c6b58357020a22440d4881b0da633bc4f944e38ce2050c1e28ab90e7a074c3ac84e308e6313c11886d31f360d42271c6710e82050c2718585044d138e1638a9b145a2b3c33887411c8a0f1455c8a110b22013427183f308d6216c3b98b3b1cba311472d44e38ce232b42a086cb01e6138a4f3ce0b15c127561e282c70d0619c482c8ae0878b0f143418e56878b0f144e2c22713132dfc544473b973614e21e2ca891d9a0b1c54d856b151236cc5168969159e39145f483c5038228421e2cbdb24be))) (q (q (ReplayFast.packedGroup 6 0xca41938a050192077c128912101261f9c4888209151d24460a1829715851f9e0a18ac300ba15ec3988a8f120e01348528c2d041e2f1409e4251940a127c12881df140a050c5618297184e2a3a0afca2106fe423424f8a6902be28143f380c904a214ec20c8a8f093e09442fc852f00ba050c561895b1942013447f890717c630b40a081a50faa2b047bc816f0ee109462fc852f00ba050c56185670af62ab45478ca1009a241c6168141027a040c0b785c504a206aa3f3ca05093e17e4297805d02862b0c4ad832b03be14f42bd8a8f1942013447f8905120e2f8c5fd8c2d134e1d1c14789e50ee1057e84681bb01e215fc6628543083225a202ec14315861d0c0af805d153e1f9c5108367233a2812470c37f18391f9e3a1815f00ba2a7c53e85f902862b0c4ad872f11fe2f8c04b849f0fce1d1c4cc838714d11f9e3f38ac10e86017454f8a7d0d5e25ea3f3c74302be017454f8a7d02862b0c3ad808d140a0d7c1b38a5314421a3c17780970e5e0534298c6c50e3d098604b868f0eb61f543098261077a383422bcbf913850c66192853c84c3025c17783d1217a00948d9408d837615fc3ea908d121901760af874302862b0c0468a5306be0d7453e8a05144206ec18c8ac1241a09848468abd0a1e017218cc14315860234529835f140a1d0c53e803f151e1cbc47f8bd108ae2af420186af063218ea22bc6f302862b0c0468a5314fa0d7c502874306ba288422b8abf118e2ba4365445782862b0c0468a5302231cbc53488fd0ee6390a046c52f02be1d0c0a18ac314fa023455e845706ce28849bd8abf05422b0439786d511fe24145cc88cf02221f9a22bca7d02be281422b85310dc7004c4b48d048a63281429784d9155a115c5478a7d02be06ec3a18a6912b609d447f88fd17c61dcc59d92291fca0a24560875b0d1e14c409a88e10c3217348db86e30e9514c60a185c90b9a46ba22bc15f14fa29a4297895b18e22ab426c827511fe23f45f18773167648a47f2803d15820a267d985cf10cd023653e8a6902be1d0c0a18ac305120d9c0468ac10d1e017651082ef02be1d6c53487430616050c561895b0e5e23fc47e8bd117c60534390871f0cf61ab42e0805d157d0536369814c811b288418581431586256c357872f0b82170c47f88fd17a22f8c7bc805d0a622afc4198d3f10fa0ec4741808d151d0a2653e8a690a5e057c3a181431586256c50289110e5e23fc47e8bd117c61dcc59d828915821abc7d988670a621d1c22b8e83151e31c455692291fca173a144c75b051124465028a7d066229a4297815f0e860c2c0a18ac30482004c089836909b22a3c40f840322fe1cbc40d88ff0d760e1c48842b1890648420afc15f0e860ac40a18ac314420d9c1ae8a53044e25760a18ac3157a29f45028abb12b603c44868feb123e29a484681d7093e3fd46b6872f11fe23f44838be30ee622d42df8f6b19aa17243b6415f82862b0c1588a2114fa0d9c5028abb0e86057c84685b9153e03c4469c41f0a81057e3a1814315860ac45108367140a2aec486815f153d0ac611381430e862b0c1588a5306be281439788fd0ee629a455d8c7918462ab2158c8d3151e1d0c120814315762b0c4ad895d15821cbc47f890517c633a453e8a69012e16fc7bc849f09a2200c158897b936e2af2158c4f90d5e33ac64782b105b925763a18c5312ba2af2469c74302862b0c9178a0506be294c94f8abd11a62b044aeca6902862aec561895b0e5e23fc48288fd17c6233c3b985bf1ed633548648abf11cf187c6f988d091a7050c561874314fa025c24f929f157a2aec22c852f12b629a439786af11fe16fc5e88be31ef21d1c267837f10920c9c0ef8d408e871d0c51d472d8b0604543968579835e15e2458c63511230c543a347c78afe2c523d0c2b90cb91d0e0a18ac3050a29a2351c2ef213119a66ee864c8607278c181833e8c9331c401f4481838a1f4a0e4c7430fa102e60a18ac31582364c149895b0aea1eb4241887308ca0e6c3568733120a321c47f8b990bf2146c33486490c5a14e466d81c9017221f435e80d90d462afc3728ec9151e19e428884810e311a8e47e8b3b120a233c5b2843509261e82334c29312b919260a18ac312b6364c149863112b9134e31387008973050c3998ac288af0dfc0ef832686331abc5e88be31732077c3a38b2306fe032418c832f1475036629c917f01b1107639988fd16ea17044ba41cb85f21ccc47e8b010ee6301447f881117c6225461e85c306860d040e58a030b823434386802883971ccc4838c2d11fe204417c80d51c2a04f412381ca85a719cc5b684b905a61b2c20e8e3d200510763398b6d0d86107497f86a3097219cc20e86490886115c12f8668897319cc20e87c717e203cc2a04457a1d210743398b6d08ae4bfc26984b88f8f19cc20e91690c924e2433987c716d90fc694080930a810fbe3398449024a03e420883ef07e121ee1d083b1075e1d34369907a83ef07dc33a902a90f30bbc2588096826f04dc252486b8c3e315c15d87d290b7083c8524845908a00440cc8a4f0afa3e1c525484594be211452a484f87f218ca422c5a9028520fe5718a5f26662842410cb410f69206e40d85b30b5e254c241481b92b62a7c2e084828fcf080457780c90a721c9426c86590026083c89b41cb8b8617044088b990a72) (ReplayFast.packedGroup 6 0x233c64388ff17322f4408885f911ee47ec19e82c1038a2a3a19eca9f00ba050c561895b155a13647ee80b98b86107203dcac50106294c0e18a9f051e281451081431586017439888fd16761dcc4828c8717f623fc5f18b9917a2044418585f912b6193c03d8abd038a2a3c1608aad09b23f7491485c30b8202e48ff841d0fbe3dac41c40b980ba050c561895b0172078c3a289510c422c720e2c1c3153e0a3c5028a2102862b0c4ad8403038a170429c917f1d92033443888730fae120c5f682931f5901ee0418a53158a0a3c5028a2102862b0c02e873111fa1dcc0888ac10cde3ddc0ef833d151e01ec852433d90f642149d442ed87624ea2041cac500ba050c561839301061b4c57e8a6884770bbc1e8408382222b04562805d02862b0c2fc873111fe23f45f1808302be42642fe416785220a344d3415f86fe42343a3850f0d5a449a041c14315862b1402e873111fa2cec1988111158217e44ad82ef05ce288404182ed02be2ab419e8a05011a059c26c8abd04762afc28a8f71119108ee3378fa50476412219ec12d0bf90bb60888ac105de020c4b482e705da050c5618ac500ba1cc447e875b0bf21424287801900ee06cc5d485fc82bf044456082e700fe15140418a8f05de288416a814315862b1402e8731120e30b44828bfb02be1d6c2fc91cb140a01343b1821511d20cf409f81a50c31061e35c84828107044456082e705da1d6c288808300fe15bc30d81b9036601dc00c8497088a139a041c14315862b1402e873111fa04445608331007e281428882ef14422cec5808905119e23fc3ad895b155a061c38c86790d0a2afc55e89390105061e0a18ac3066200fc5028aad02222b0436385110372348400485cd09b232720afc14315862b141d5874f0322017439888fd1602381c534412983721b1a088ca690222294c0a18ac3158a017439888fd16021dcc47f8be30bf2256c1d183011c0e17f460f8d4701f606ec4138289153d0446534814315862b1402e8111157e1cc44838c2d11fa1dcc2b0874d0e9e1b4c09485e9155a0b04547815f1a7e386c5108a05009a061a0afc3af217a42ec6d68c97069223aa094cac502862b0c0888abf0ac2017439888fd0ee61d343698fb30e7a23fc5f185f912b60a244748a9f0a8a057c69f8267012a2f6404b919d0762125c094807520b61aaa39ec05d183e248c61484b88ac3050c561805d12b60e841d38d3f23560d340e18731153e23fc47e8be30ee60a2425f8c0f003204945564111958a050c561805d0bf2256c398824316961b5447f88fd157a1e745f18773032604445298a69074a15841448a9f136e057a2b0c05d02862b0c39888fd0ee6241446785e70ac104460a1811115851cee99a81aa8ab3342c5b489290bde418a160c5450bf201740a18ac30ab22afc39d82c114d22b043988b4b120a23f41d288cf0ee6158239dc56f075e42f403f904685831a3c1a5834d2752049403a8e97058117fe1508a20858301cc37486c521e6449c24b82c10031158602e814315862d2c36a83a1074e1d2c1a58779041e10ba2acc56f08922bec2b0807f0ab246aa2feca6916021dcc0a18ac30e7a0c0460241c582862b0c2fe83a1009a050c561805d0e66241c61688fd0ee624145fd88ff10522f8c0e281870e9d17f61a680fb0a6630c20e2c04d02862b0c290851f0e5201744ad83a1183e1d3453482891ee63c9432687eb0e02269c0e28762851f050c561805d03861ccc47e8773120a233c147872509b23fd408e8e1b041e34a41d0874f0b9a159485684270cb62afa147c5fd051e25a40a18ac300ba070c54f873311fa2cec3b988ff17c6256c11381bb1a0a29a455692291fca0a24560875b0d1e46bc7f983d28bfb050c561805d03862a7c39988ff051e2a3c2e08a2112d223f459d8773120a2fec5f1830b12b60dfc2dc8a691576170c6828aad24523f941448ac101721a3c8d791ff0b9a04d43a591b71ec90a3e0e1828f09b2103e9d58577088a2baa147c143158601740e18a9f0e6623f459d877311fe2f8c4ad822718e200f45348aad1582075e9148fe50511070e0a189b302be070c502895d0fe231e44dc8583083e47220e1c15f157628840eb8a8f081e077c0e1908d0652032448841c382862b0c02e815f157628840eb8a8f009a103c0ef8b570b7e1ccc4828bfb134e0cc40e1841f0a82032414b41c3893e01d415681df02862b0c02e873311fe2f444ad8abd040e070c1478d9316660a3439d428f851e1abc456440f809a050c561805d0e66241c61688fd0ee6241464388ff17c6256c193832b22360dfc53480c9093e1d1c0a086ad0bfe17f473483f30e9e1d2c7a287ef0c962af20ebc143158601740af873311fe2f8c0eb83270656446c1bf84190e8e1ab45f9840f0126192c3568abd0d5e12649018ac0881f2ab40a18ac3157601743998a690b7e446c24f88fd025a4e340e186ad00ba050c561895b041e08dc55f864b157a1aec636861f08ca133c21a885721ce1c020ebc1d70652423420c854083af050c561805d02be2aec39988fd0ee6103c0eb834b074242f461f874f155a173486b440f864a04b40af89b30126103c3f389b9040642145f9897b217a0944850908f0132413c1a8497b887e30523f3c40f02be04b4103829d04a210fc6a74251a17a0f3c0df819523d9057e510815f121a)) (q (ReplayFast.packedGroup 6 0xcc1098011033206f45bf8a9d234a3e1c4b884b5154a04fc024859118aa248c06286831ca22a9a106c033037a46943ac8b7f199a0832109c011033206f44b8867f20de4b146a14033876600440198199060a06f43ac821317ea45321d9c033002206643524305a6aa084a12bc4e7140d00ce0198213037a095c8a3867f188e2d144228305002109de1fa83d684af48d476681bc8067095c25a8459037a084c2b58d11006623e413b894484af084c3388b27037a095c00882130ce23f9c25a84590dee23e41828845078a470a182cd6d042623e44c189231242205462a8007147227dc1d989ae84af152c109c59f0afa19441098aa10ad606f447c873f1a1e47046d991c2842715f410986531549084e2b881bd0eb215f432982571662084a12bc1bd0eb21bcc3178d512299084e2be8a0111f2004451b80070fd20e1417d81bd0eb2012425a8aa7167e3b441828aa3143a14d48dd804d06c2201412b8d1b1086084c77a882109b1194e0de875917c119460248651037a23e43ac8757002228f45648aaf1596001c4908e508ca315f40de86510ca63b3451b46538afa06f43298ecd1549194e024857d0ca623e40088007111202ac25a465398162a72328c049096a23e451e8ac9155e148c0088d6d000e22245e144b5896a19442be8a8a8ca312d467f81bc8c5f00440cc8d428c0300442ffc561238116062e9804889af176445944b5837a167c25a8ecd152112d648981bd185616040de8c690e7e1d648e043c5837a451c5fa805907890fc60de89b3272619c426b89b91eee2f7411c841f2142150425a83f1064a37e422682508bfb001c4908c928b3f1584008457d833200422b0c5a900910dde47c8845060209cc14c8b8306ed14562d3899489ef16a400844d78ce24e44701427d923e272c7c2424d800e2482119c5d91a1106f600880490b5229fc008819914f215f43cc857d037a36cc26b41bd950a01241198a77049a15f413e81bd14f509f631581a71c7e1d02126c233002223e4019824d150a29ec4a58a7714322a048b286af233e18f41e589fd009a01242ef8523194e211413e938f0742247c1a680c901f6194213ec8f90a46123c2ef825d0ff210ac07f8103123219f413e8785060e4092126ca85046615f43a08699006623e40088a7b129629dc50c8a810d5e467c1e592e313fa4e3c48f809307b609341d0834d01f601242918e7f091e22245f187471ef203de2d980f6849b23e400886af0c7a15f413e874d124624944628ce90a761bfc1f9824d0c7509f647c86db00921fe42918e5d1232248c183862310dd08ce485891322cd06f627b8571006624b494e8b91215201d49a781bd17e219c44b241bd8ae22e44854820320122f9c0de868904fa077430a823300fd13de2b8879886df001c4094355809a3da2080c35505f227cc080836f04222612273cd6d19a22aba26cc8011f2d12e647c8a72827f0d3c6668f8480bb1e7c17f813e8093017453e400b983e0c04024800b0ec9119e392862f173d106e2228018875f194c2a9435385fe1c0219ec76912661802160cef1014d09d61188dad04cd017602e8ac48387196432e86250871050e30f88ff17a22cd40f588110806050c0278365230a313449841438c3e23fc5e88b3503ca07b45f68905190e2e64201846b08ce12a421688df0b7624c429c40838806187c39784f91f9e4be448281eb03da321c235859f0f26438202ec05d0e8501ee27b8e8a80bb070c55f8ac502862b0c02e80830e6623f43b98a5300f62aec5348d8d1fda390c56081c3157e2b140a18ac300ba020c39988fd16021dcc48288cf11fe294c03d8abb12b616fc157833d075d070e3278ac501060b045294083958a020c20d8ac10972070c1188d3f04ea0e841a944b980f6089a20dc083158a01ec86481c3044d020e55f808308362b02041cac5010623f43b98abf00f62aec7f68905119e23fc4ad8a690b7e335419e8abd0542070c78e441b958a050c561807b1576256c46a8a68816b02d438b43af8bfe2af213ac07b069642f41d090cd0de609d447e87730e9a1d3c384845121710d4e02e807b1576050c5618c1715590cf65f183399ed62342160ca6906020e8c02e8143158601ec55d895b1f9a4e9c39985db0bb223f43b98b01180a22cc3ef407b80f629f2147c8fd0ee62414467828e852f0764733428f8daa303c2198c6f0413197431387d2838b10cc2e78e6f0949057e10489c2829b04d47b2413f8a4e2252097c6b5098504a6703810101fa0f52088c2f91809020e02e84b880f701ec3a18ac480f704445608ac500ba050c561808314a61a3c39888ff17c601ec177814d224e057c094920c80f7050c5618ac500ba020c5298731120e30b447e8b3b0ee624146438bfb02222b0434785f91442070c1478a9f140a015c03d8abf038a2af409f8aad09b23f7491485c305822a3c3428297025e1bec5cf412f819204bc1948d07211a109c972841b06710a5e14b85cf0f9606ac0a080c906a60ca2160c04d0866163414bc6e109d61d3209fcac50106294c0e1828f038a2af47ff807b157e2a7c5028a2102862b0c02e8731120e30b447e87730bf2256c16089cf151e3fc47c283db009a077c07d8b570b860a5c09f8213019a345c0e481aa838b01ec55f8ac50106294c0e1828f140a28840a18ac300ba1cc447e8b3b120a) (ReplayFast.packedGroup 6 0x1a1c989483f86ce2182416c02b11bd209e002891890431a4c654481b805e228a40cc02d10f9202e03f9134822b160c08a45078cf2141a353c6750d4d200637588bc8fe315ec6ac47e78af64da2239c67508e51e6634993028f27322c2b5477f8bde40623bacc7b0ad51d9699184b48ec3490425c475fa3ba137a3aed15306811d668ed83f48eaf474c25c46d98db207023a1d0450af9074620881d08e8323cc761426d80aa1a04136473f8e5e240447f88fd120e16fc2de8be30ee622d468985c91a2e1db239ec6f711fd1c26519872f0df723fc54486f7800e298236bc72f086623f459d8f611df21b7c370880a84db08c45b1826d12aa34fa26ac56509aa1dfc22a46a58a6a15c471784de8d3f2b8495284e68d3b1c7438c82e709d91a6e9228b0e8d330d7c505424d849a260a008c0110dad1a5e008883e8d170044416468980222642341c011221902f600880bc8977004425d467f80222582338c01111dd198e00893388cbf00445b9465380224c52328c0111cf118be00891c88c0300448d745ff80223c2a2cfc01122611666008913a8b2f0044894459580223e2202dc01100b5164e0088c388b1f00442c7459180221d7a2bec011145515c60088acc8ad700444b7454f8022164a2a5c01114b914d60088ade89ef00443ae44ed80221d82273c01115c5137e0088a9889b300442cb44b580222ada247c0110b29101e008859887eb004455443f1802229121e5c011141d0f16008869c8767004456d437780221a5a1a0c01115a90c16008869e855b004434d426387e63c6212bc1f522e107e60928bd483bb291c2d48a3c83a72b7452f928b15ad07060088a86837b00448438a868333004452e8ab714e6498c50740f780224d4207ac6c70e3102b60088ae315724454443854e80c7160c76a403380221d7c07a4011802221140de8199009200cc03183cb038202b476688f907461d3c4918c550b3e095a008c049002216a40ee81990066018c1e581c1271e06f46238ecd096a11641f8891f01260f6c02481d312be2b2c5038aaf158e1b6c36e80f718aa07e473f8623123103de0e981bd006606647668acb0022018c25a84590796070462383f1158e1abc0ee86db155e257c02488f9122a248c7b5874701ee39720fcc063033200cc1e581c1271e06f47668aaf0092148c25a8a0703ba074c56586dd0db6116462383f112be247c04983db11f231544378e7f060e24620eec1990066018c1e581c1271e06f46238ecd096a11641f8891f01260f6c0e98011009223e42cf895f1596281c5578a23158e148c0d48f0d0d5e123c07f8103124618f433e88c512321e145dc40638092018c0de81991d9a13dc56441c180c607040de81991d9a167c56441c1837a00cc0cc856b164e02b40e984b508b223e41e58be91b06137c4228d1d080e0e8c4c180f30cbe113c3318921012620a41bb81dd03f201dc01281a79eb21aaa056c581033217340d38b2f01f623e401981bd1d9a018c56483cb015a074c2b58d8309be21145118a0706b6381c40a8923102e33a468e906303020e8c1808acb158e0044357854512be18f474a8be31ed6130c0e085b30b6a25d20d3c1bd03323b346b640ad837a06647668be91ad9018e0e981bd0066066476684b508b223e43278063048202b434c81a70b9a35b42c0908b0ad62b2c72789a3137e14f449180f31c861d3442283a113720d2c03a841f0d92420400a41a783a600440cc8049037a3b344a6819903a612d422c80630482193c05686990066069c02481bd1d9a004436a874b124616a44d141a783a612d403181bd03323b340d3801104c6013415640ad896a193c0e981bd03323b345938d6d060a167c72780ad0e950c160de81991d9a00445938d6d00c612d4131804d03a60ab647c8ab512ae2abc36a84f90e961dd44918925124e217c67488b509da25243cd4263837a066476682630b3e281a131c19924be00ca031c64f00660664031925f03a6066401981bd13ea0c1496d41a78092074c4e881a70969018e25a81bd03323b341a08a2303a628a427c893b00c61c9432782630daa1d2c6848923124a249c4668ce9116a1964381918900220ab43cd43418c9e074c0de803303323b341828600866b0e84609427d8a460122031c1bd03323b340088ced037a00cc0cc864f04fa0cd45f081d31d9a004403185fe866b074c0cc8033037a287c91983058d1626ea131c1d3037a06647668d6d0ad6098c6d98ed684fb06f40cc8ecd096a23e42a2843304fa0e841d1884506960d3410780fb0aa631544918d6d03a606f40cc8ecd096a339456588f103a606f40198199096a3eac88089b7145109f625a81d3037a0664766827d1596069c024427d98ea12d20e9c1bd03323b349dd804903a6148c9ac41d3837a06649aa80491d9a00440e9820d8b522b220e9c1bd03324eec7669359009206f401981991d9a00449dd8d6d26aa12d49de87571a4e074c0558c5512460834422827d271a083c47882138b522b1a106c1bd03324eec7668d6d066906662be80110d4a06f447c801116fe46940cc8a9d1402084c50e820d108a45641808d6506b60d0440c888f1cfe0122106c0110332084c50e8033037a46945008b7f0eb223e410693550a962a9c551935d12fe1abc1d084bf0c7a2a740248d990ff24a4c0818389070e206c33e420d841a)))) (q (q (ReplayFast.packedGroup 6 0x6ec2bf87d52329278e344889102ee0ccc34582ef04e20fcc32988e30eb606ec2bf82a70faa37ec03b4117964a045c2af495193c64a4a152c0ef0d8d09c602a8693139a0a94138489183aa410c4a883f08aa32f445f188910c750cce2a8872502ee0ccc1f8875d0d5a0754273833d124201244f1874f0972168486d49eba2da12e2458c51d00911546458817706660fc43ae81d50aa2238e5158570915f2174457892108d227ac6c685f28aa314d42b984e714fa0fd42a886ad0506278c25c8007070a45b486d8fd512424a4c48a8fe1183e06343e288e304f129f650284e694e72f445cc8317862e3a0a529c109020e19fa458c33303aa05dc3ae83f1116212d2277c4ef0db6332460748b18d5a01060208048862b13d438241a98dba0b72020c4e70a6a15ac2d985b500822304487845b0e8e119418a81a90c6a041c3eb41a9890606a436e86db0cfa0eac3fc40418ee62cec02046d189ce16a42b84551804a1b4219ecbd117c622c2199c12d02ee1d7435681d50d161a241ac9321127e294c523902f03e628e45398a3d00fa1cbc88588ff11fa241c2df85bd06660ea41d58bd117c62cec45a833d0aa21d1c14887250c6929ce0f980550376162449e8fbb24aa067c34086170c2a018428592510da129a634481d515fa308c75581f30ec9294e0ea835914a6312452ecafd1461294e3af872f26421a240ea83590dba291c49f81770eba1ab412088ff120a23f45e88be319d21dcc3a3817508021c14356868903aa0d649908a4711fe2f8c3a386db0d16090449f8a4514763de45184a3b894e13a40ba88fd0ee628f40dd8a47127e15d4671889f0746260c3e185c50b9a28ec30a4401851a1e441708c8d08021ffc31193110c75291627c8d7f0e5e2e3436e88ff0b7e16f45f18791051a1d1a0bbc6ad03aa1a24345817720860d6436186cb264206d452280ef022a1d7c510909d147929160bb835786ae1d6251dca47127e2884397910b147a23fc47e857317c61dcc51c85e90511286e39789ef946227a63e1804883a301546ce8daf03ee45ec22181d086af07541ac8347940a291a0bbc6c309ce0fc40bb81a393da24820bbc17703aa278c2b885810e9d05de1f884e703aa27a40bb80190d1227b4490853509720e8c3a686d30daa4bbc1d9417783aa0fc41ab83cb0d1606ec273853505f21ab434482410302286c4f7837f0e8e245448788150ee61b2c0bb84b907463f543a78fb31c86307c2e6864d03461f8c07d8ef1068d27be34581d507e20d5c1e581bb0d1214d42738a1b079e0b544f74a1b83020be435683a1034212e400383851fd2436c7ea8921252624543a68c1f1f66390c40486d30b0e19f41d986cb0f921fd44e981631dfa12d419085df1cd90ba608d85771b5d0a9e17482a7241127a650d89e9145715842734a1b8d8627a435681d50d16410c1ac93210d9606d450d875f144313e42fc8a4709ee1cbc5c688ff05aa2f8c66383d894371b2c0ea8359208627a43458689022a370c3ac49e983aa27a48218359147a286c8c986ca943707544f48359148e283e3ac8a058b5e01224fac72f11fe241447e8be319d21dcc3a385c10dfe3f84146879093d327a42b849ef8a6a1ab402486a109720e8c003838512424a4c5ad8e5d0b9a0ecc4e984b493d31b0c29a86ad09ce1a2c0ea83f106ae0f2c4f1868913d212d44f7892113e3397402449ef87e227b600384b893d315cc2f689e90dde274a4f4c1bb07661b5491b874c93cb308c51849e3874612e24eec4b10a2527662a5872f11fa1dcc48388b511fe2f8c4a189d10b7e344c3a685db0dba27562de876c93a719d42b990fd21be08ac4c649d18a96250c39f49cb8ae6332a4e3c5db0bb21d2438191891ece1a4634882e0938b326466a8fb30ed526ee1d0910a9347026404e92e6933315cc2af49978d5e30720eaca2f0a96297c39788ff000e292206ccd551cf6146c21d864d06b2041c3d58b5903aa03624cac5b70bae1cbc27c8f4b1202241447e877519d22cec4e48e7b030624cc87d876a9323148c78685c91fca3db475a89dc93130c2c1b18742930312d41b28a0292ff46ac95d834c92f719b41a48c971e8623aa4b8cf3d21d2159c49490091d9e157482584550a1218524b7c01911e63d0a4b2c5df236d258633789a892bb06cc479495b8eb6186430083c719c10d46118835091173abc4458f9692ab0b9c167871e84b301341ad825892a30d5c1e544f1a10a13c249cc21d206924b620b8644925719d46cb49278a1a4ada492c5cd097517fe1b083ca8b2b0fc42ff85951d8615f243dc87b1421246655c84e71c222aaa489c6cf19cd244608387169217410c9cd868891f30c2c1b28761000e2842478c3d902fa052a477c6792741237e11b93a091931bfc2548702917b15bc03f904700310b367fa82cd1c3522ce2ef8048915b484c32e488580fe3cf2383ca7b14f2146c66d406780ce2212170c70705c1000e17e80028a6f1c9c29b48a388662322447c51d268d221e011844f16092216255892a86f7003c1bd46079896139a001c0030c0d074e0e984e682230d6408842d987520b621eec58307b90fee79083fa8fdf16f43f7487d8d2621e2280c5830a010afe3ad82be8aaf19e42ab45218a42221228bd34f0a2d21ee7ef84e690c33ec4273485fa372139a42bd2f509cd09262bd8248908b) (q (ReplayFast.packedGroup 6 0x4e3215fc2291c1a0d3c134819d05860eda139c98b06ea442a135c1bb0afe1f5212ec1931fc509562e9879c847f11242b786ed0cf2144487e92ed133e122c34d805683df15d444f41d58ce611245824157a1da123c30e410d83720f04951408584d209ac349805880c3420c049404b82f21b3a010c04904ba139c12e84b904ba008425a81d507e2177c126402185d21a24345806105de075412e804b1122139c3b283b30cae1a8c9cd837f00421d7411f91270a1e142402484df0c3e0fc425c800711962e2c40983a10a8a0be42b5812d04aa055c415886f0a3a0fd408680850dc207ba086c5290a8a04b4086818100320b24387410d87aa193481a87b30219055e1f884b9000e232c5c588130ad616648eb815704e607bc35586e1093a19341ed87b307aa043481a42558a560564395423f8ae64e6c35182ef0dd21b9c88b85ef05ea158c8e590ff1dee08fc385826a804315cc9cd875b03761d9417786872162095494c82bf0dd2445c03f82f50ac623c40108454843f0ea4370821f12390956343825490330a6c25c476585de19ec35087598fda12c46fb8cf68d4f114433246a18cf60bbc9cd9041057e23cc88b85ef13310ba6345806104ba224405488e28537001c81b41af835e0ba20e8c583022a07cc340805503760a6c49e406184ba139c3448041009601843468b6d141d0186030825d11221a24020859f03e622cc25a406184ba139c29a804107e22244344806103e60ecc36a81a30e95018612e84e711221a2402080550d1612d432b81bb0b1224f47dd819d033e4a3c30a850b03a2167c340806124a201dc08a8a0e83a30104448858904ba139c29a83f10ad60754344868b03a23b541d987590a3616bc41184b88caf097447146038ac215c216bcd5b03de189438041ef9ab6196432b821f05ad010612e84e70a6a07541f882f90ad6012c44886890d4217e43b286d30daa1b7436d83b303de1d7435780410a8a12e41d18007070a45b486d89212526180c48a404189ce14d43578041096913ce2b984f283df19d40f786ab0d4e24ac799828083df191489f857f0a7a24ac0f7476584ba139c1f881a304ba1d940ea47f19fc21d2c1b8874c8ed315cc03f89cb13190b763ff88a505ba021404485ea8ecb2bf425c46a184ba0fc42b881d50b021a823afcce90ee6271a350c5350ae2139c2b585bf0b7a1a84241838b0d6e2542350c5350ae2139c0d186a08eab1b743aa46a19fc236343aa874a88c73f846c6874b0db61daa12ac92d1a46039412a425d83aa0d6451881d506b2291c35087591e2e07541ac88910d12118c12e875f03e628e402a876526421a843ac8a47127e1a2c0dd85890e5e3eec47f88fd03022f8c3b99229051109763b482d50eca4c84350875903aa0d64523825d070e0e8c448868b0e5e442c48285b90e8a33a438284c314751da63b293210d421d6412e81d506b2291c1c483870d12118c1bf893f1122090434585c10b721d1451e81bb079e1da43af872f13ea241436e86db19d21e4451d87048ed301540f9858924aa3eea0e8c1bb0b1207423b2c6a10eb209740ea8359148e1a241bf88910d160bbc84c8f168d4307541d186a104ba0dfc448868b0d120bbc84c84630cf607541ac910b0b9a01f42b681168d43075434483590746118c02588910d4228f4624874d13061b4c2e6876513e228e23b2c57f03e605fc4e9855d0abe113c08d924520fa1c3a350cc49264209740ea8359148e0e241c38689127e224409682411fc236346118a69130627143b487650ebe173426b856d0aba2f8c21388ae88c707541ac84632642290439788fd0ee6390c51844638d1207541ac825d06fe224434582ef21320f7212ec1d506b209741eeca3d06671584523429b9f76067c0ce87f100ee0f74030925084bb1a240ea83590d16012c19986d304ba41049908a4708c6265c3ae425d88c61d7419981d506b224fc344868b0d421a4c33d875f14821b7c5238819147a242c14d83a10866097402448198e5e23fc48288fd17c6233c3b987471b1a1aec1abc5bf11a10a6e1ab88910eca15b419986890d421a4c34582ef08c61b4c02581bb21321f54750807705361c3e3558f571c1d1a86231875d03aa0d649908997148d180e0c6867d11d205642d0878510dd13ce03f933a88c70ccc34481d506b2118c34386751d55118e1ab833303aa0d6449f868900962244096868b125a348c072846326423aac36e82d31256291c322875f213a107c51e80770e5e058c0da88fd120e28843b988b50d6a1adc6c6876c88c722441ab804b125a1a2469180e506661b4c0ea83590d160bbc38d875b147a1cbc47e877309e6279451c43b98e3a37dc33243338e5e23f43b981d506b229720bbc773245234dc33e404b91220754344868b0d5a0ccc177804b06b2291c0bb8a3d11c242620bbc04b0d1207541ac88910666291c0bb875d0d5a090439788ff17a22f8c3a385bd0b7216fc3ac82a707e61b1c0778540854f18cc31d862305222062138c3a907561db2025c8e311221a2c34481770eba0ccc0ea83f105f2278c17782710eb60a9c5158759077215cc25a81bb09ce137c35084b9000e217444486030c3213a438789cd1082012c1d98d6908c5180e2e68603236e1c8433d83b287731d6c9cd81bb0d5a413430e81a10e1e0ee44d180490766147430f880e9457) (ReplayFast.packedGroup 6 0x442a00dc52100362aac51b80a513e1006e1a380a50036014485a82150e6a23fc502841d90222f4456b8a9b268a4e140f442158dca19ec7998cf50ed107a6516915516ba398459a8e9b109a12bc14a882c80cf1ccc47e8b3b0ee63f9420e4051940a0d1c052801b025a2ae456b914f03d2297c17c805115364d1439b88ff120a2f445cc88110852225464385390c42035c0688067105a07b442682950c7501461a380a503d2297c372801b025a116402880271511014617c8ad712e628b48aa873511fe23f4408889526f21f5c3c2878700a22d5c10a817683d32b5c4b986f3219228b48aa873511fe23f45e88811167607a454d8baf166a3a0c06b8bd7095e0a5442541e98dca01247b7899a814b1c24010813d1311006e00d80a509ce0d041f883f5079603543728bbb09be07a4010854b11ea07042be875b26e21ab433141e99776137c1f8834109ce43242be84b906c23ae417d83850e4a32aa0e5c13d0af902960528021039627d400d81cb014a00845028bbb1422035439b88ff1732223c02441cb814a008400d85f90de6291c51f8a37145e1ccc48288fd190e2c043728bbb0b82072c33d8b81041e400451841cb946a100c4fb893f0a8a193c50987b303163b2421384c110e221cc3368851041e10f4852851f03d245fc24140a58036072c0528a011556256c60d40a58ea643243c7873511fe0294445ca6d000e2b5a052cbd1014a001c80e8a1713f6298c9bb8eb8814b284454d80a51459216e42d84648397006c3a985450c9e17e43798a47147e28dc4fb8a3508061cbc4828c870b8243243728a130f66062c7648427098221c43368f43192e2144475843d07b603e200dc5210036008444581cb13eb2aac4f8c73312b723fc45dc00714c9072e445801b004222ec4b181cb15ad22ee445801b0dca281452f914f1512284406a82f906764c5c51680271535222e00d802113ee28e4517873311fa2c04431c0eb1461072e5048ab114ae146c08281ca90b71ccc47f88111732035476f87950a7214dc4ad401b80361ea638481c08df71bec399401b80361486273842b940a0fd209ec75b05de0f5c3a0401b8bf21bcc86486e50f1e1dec76c872f11fe24144838bd117c620445fd8c2d1dca10ac00d8aa3143a28048dd8a8b08b634ec026888a80371e3c76c872f120e30b477288fd16761dcc47f88111732170c00d8a2514122ac454980d517fa146c7f28aed07ee04f200dced90b861e3c3978907185a3b9447e8b3b0ee624145fd88ff17c62e64431801b08b6170445d81eb08ca3f945ba91ff0b9d10ae3978905190e3b643c78a3f146e27dc51c8a3514261ecc2e0804d0b86100c213842b0a4219b43d4885a8ef71b9433c880113362e0481390bd088608dc67e877a93cb0bbc33d8baa92b72bc42e182fd05fe206a1e3c50f091e256c3ea81b3078e46cc2fb486390c607ac9bb49e38c4618d24e9c5d71c221ccc21388fd19761992495c92b14ad050e0a187970f110f5e0d983b107ad27369d78059175527165e88b99112a16dc2dd8656934b1e1424180cb03da0c7a048c4f905f235fc5c68d8f01221e424d1c36516911f4e76587d2933f42f44bf4999952a29347218a62932f19343da87788aef1a04396423d859a08f47fa441ba17a46820d7c11d0aee06bc628841a8aef15dc575498d94020d9451b49858e9e25461d08d3e925744247e6491d89f2271a01dc51b0ee6363401d45e18bc220e234cce430d310b0672190011c0e0c041d182c09083151447e87731f9a2bf41d185cd1081242e3408e2291e31e1431948e194b644447e68a708f1f47543a1418383061e3c588476385721d8a32bc6570a711ece4fb8a131d7628d232bc8ed01a21f5a014cab50bbe2a9c3d990671c2200a415e84cd031e05322a4c51d1b21041e39988fd0ee63ecc5808d4707463f3457e8e0711d21d5408385490cad22be17c810920f23f849c286210c9a2d64380876f020e341a0e4c1071cfd04f6026883f027a06ac07f81c889a73374269889488cf20b4233831e914b1b94824489f8c3e1ccc47e877311fe3fb49c28cdb0f2e19f23ddc0e306550cde3dd833691233fd408e820f24561592420c8ff11fa1dcc5808e07001603ec09684ba805f00bc015802d1f3224fa3c9c793127d20ae60389568f332acc50587991109208e60287de8fef177c7e647b78ce6328a1dac4a707691ece9d98ab4875f0be498e8cdd0c4e1c0408383ae8ebb285c00989fa8d371a6c3ae86f100fd1d96224866c8ebb1a6c85b8b9c8d3711247a1875c880b232434d42218cfa173c24187af080a3c62060c79f0cfa03044348ec6839f073c110405d8a8e01723aec07f15f51cae1fe89848e1f1884416470b97a22e6444a921716691bb627a84af0e090c6e1a9831a816b2cec28d8f3b1cf64c5c41980b48dcf146c01d469b876a1c0a2e3c40308d645fc27a85c6821317a408480288d170cfc44a87b71dd6090418246578f0a336a2b1c0cb01fa04ea1a9c2fd06a514ae0558aae8a2f0bec3da87d90fee490c267445596d2342c2248e93024a325c61785f501f2015c862405d88520172006c00d07c6056a209cb8f0c750f56786874b0ba62aba1e0c4b70a2d0ba65ef8e5d155d0b2607882c8857f115c03b416183ea0afa063c07315ce150420980f92442031c0cd8160859310644d242c38452))) (q (q (ReplayFast.packedGroup 6 0xc3e399890519d223f428d9229076a37c4033423580420de44c440d788b225cc5708a5f14221cc417c81f311fe241447e8843145a45540408bd110222fec4268f9106764de406b8234861b0d1c00d803b00921a6c054822d8e6623fc5cc8b510b6216b428e88fd16021dcc4088bd115c2297c2ad8111273a0be42e78cdb0a6e23b201dc01b0e661164327803b015223fc5cc882b11fa1dcc5708ab914be48a4457403b8152006c1bc913c803700ec00d81cf87ea139c2dc85708077174401d926915ad00ee00d8dc50076050e39788ff000e16e4535406b93ca073c02c403b80d6006c01d80210e1237141b289891422073c56e861f15362b3c9a289730e5e23fc5e892c103ca0c3453a81431fed073e118874107624342035c01b1b82006c6e2806b0036371411680a98e6623fc4088be308b602a45e8802f039d02a639380a8845b006c01d873311fa1dcc47f8dc5159e10748648a5f1b1a08b417ec84114e908b656787731b1a25cc88a86e7157100ee2e8801b1b82006c01d8709004237144c4837906ca08b401d801b0e1200846e2898906f20d942dc895f140e2b24410861f26a6147c557422d86622b74508861f0e5e208447f890511fa44548a78ab9119e1dcc59d92292216131c0508fe5107100ee01d8aab13e228da01dc01b1b82006c6e2803b00d71ccc47f8be3102201ac22d822d16ee02a40e7c1cf0e6508b639988ff0e4e1ca4416406b8e66241c45a88fd0ee6241446788ff10222f444b98add159e187c9c280a1045a227c44a90750bb6345c3ca8f470b76119201dc01b1b8a1ccc47f8be3102201ac01d800708b602a45dd82fc8153188c05442fda0f2299a01dc06b00361ccc47f881116ee193c6e2845917762b3c39988fd16761dcc47f9115229e2ae480289190b9210a444a803b24523f941f38827087502a631085c108cd01ae00d8dc505f64662029c75b037640fc442401b80d60d0400d83f507e2014c26f865301520ecc37985f90ad6139c458861f0e16170c421880f1f82217446585c111821aec0688b8b166a079421641418e520c341878bb080a7006c03583b307ea0fc41a08053015222c430f88431182225446583f10382187c01e83cb06c215f4349903b004e0bbc35686d30c6a358c4ed405380d6006c02983f481530bec25c405387660fc41a083fd05fa0fc4273855309ce0fc42e181c11162116430f84e70ad6225442187b91196248446088051be602848f984830f1219f468b80a90796035465a814103d6014a17ec3f10682139c17e85538d760e2e1c581ed11310bf61a083b30c3e0fc41fe81c105fe0bf439484e701520f2c06a85530b86206a2a9c7670a710ff625a851b0766187c273856b086e20b444488cb12423f9405085cf07fa194442189151182116c2e191f308c90ff628d861f0ad60be417e82ff0f3e19fc2a9886b07fa21940f58bad17f91d9e3b388810d5a2c6c81d863703d615f2416cbd117322f8c9c2889508b6170c17f881b247614e23e7c11d18a22212216c06f08ca21dc35e84ff07f210b423047b38bd2442c0c78d3880d701ac2e8c5d1146d1e1e3cf886a82b710a40508be308b647dc00388930bbe16d472e846511a2056c35e83e320411746555895b0e5d0e361c68f048a3f1cbc48288cf11fa1dcc0508df311fe2f8c22d8b3b1022336c2148fe505f20bfc3cf88d10aa621ac43281eb06c63aba21ec16d0e6501ae1a3806b07c31cbc44588fe82db23fc0038a6c80d71bcc2fc801b068e05b421e806b0e5e187c19e88ff17a22c341f085c317a24e14214802113120d94498801313fd01ae4b38a9508061cbc03588ff0e4a188c3108be3262e170422d882c887b17e4379897315364d1456e861f00d71cbc7e788ff120a07ac0f28bd10e16321c39489310f2a01ac3c388711c6e05d4660804e867b0cf421e861f0e5e170c47f8bd1161a0f84214851b12622a3221ecab312ce2a5428d84030e5e170c98b88ff0b8203445f1870b0fae174219ed14f15364d1456e861f0e1623fc07b422d85f629d20b6c16d007a1c220e7c8ff270a0f820b6c459068e006c2fc822d039e008422c843d12e6284456e8a5f01aa187c84982f911fe241c5788e4917a220449c28e39185a147c82a879503d607b4380878700a605b48fc84ce839f15bc2a2833d039d1e6647f84c1800e29ba19ec511087a1c243c783650eb640ec17780270f321ab4369861f067a24843a6874b074217348e683d0887b1cc447f8bd1161a10f20e7c6f3039e284215dc56f0a2247c430e860d00fd073e56e83650e6a23f43b98905119e187c198854508b237cc45883650e6a241446788ff270a20445cc8bd10c3e03544b98af123f214e417f83fd06a61c5c46b87e110a63a7462b82bb039e2edc65282950d7d08b611685c30e5e23fc48288fd17a22f8c467877316762c3422d843d06ca2604505851b086e3f94468443d8e5e23fc5f1845b0b864e141f0861f0b82216c50543e18e5e23fc5f1845b17a2170c8f984650f2a336c17f881b24463eb2116c9731422453c56e8ab906ca035430f873515e223fc48288fd120e0bf417f8b99119e2cec616916f19363f741fe83e106a61c5c3e7878900a63efc0a041398eb60bbc1eb80850dd208b409c912681631d6c81d82ef004e1ab436386d30dd206b405840a5804e0f5c37440519e26) (ReplayFast.packedGroup 6 0x3c544406d92e6037c036400f80ca193c00d852f0e62003c47f8bd1102200bc0888007142e050635d873111fe16d435c84d11006133c42487e511fa1dcc4828bfb10222f440f580030e8a34ca088ca5f0e6223f43b98b01273a04443278d8b0fbd003e19880650c9e006c297873111fe241447e8bd110222fec3b9802f028216d435d86b9000e134426787e51006212450b800383d647fc16f8253044a003c0018623134e0d120a0d15515c21cc447f8bd1102200bc89280df095e14bc2fc81e915363a6c2e5806d113a0a5418d40df82e605d4191406d83de172a032c64f003614bc523893f147e0504517806d0482037c15e86af0e6223fc5f1874702ea23f43b98fe116022414674882917a2019452285bd1b1a08840688291108e350215ec6af0e6223fc5f1874702ea156c2d982210b661cc447e87731fc22c044828ce911fe224c3578291051a2ecc37f87250e4e18846a380d10c9a21a43c287e309223bac19f83430e92378206fc0df0091088e266814c81bf290c519806d048205045178a3f01be088a159c00912ba009a111c93f148e193c39888ff0b6616d45f187470566088639888fd16021dcc47f8bd10906338c3f083010746400460283030445037e036867b0d5a1b9482081dc80db05045178a3f003614bc06f8a4714261cc447f8be30d5e1d1c0ba893f02ce23f43b98fe116022414674882917a201942fc85bd193236344a2864d19c621241488fc31a8101960ba86af04421c9c3118d4701a201943fa87bf113617140368279071e0e8c0538e0681bf037c024422d8746351c41140df9466290c51f8a130e6223fc5f188fd028228bc49f8a470c9e006c29780df0e8e16a40ee85b30b6a07a451a8041045a0ace7b58a30845b08b467140df947e1cc40a08a4700361aec35c80de845b020c2f840df948623f45098a2f127e291c327852f0e8a07742d485b503d2133c51a87ab0082020c06f85f11dd9020e0268082828328fc00d852f02821cc447f890511fa2f445f18ce90ee608b41598a470d5e1d1c49f8a311f660af426b8c990fde1d3a15eca311f66291c1c3824102ea1abc49f891b0e0a0de42008a34856724fc523825b8f8628c2116c141003628fc509852f148e24fc02481678d5e1cc447f8be30e8e05d42ad87c30b5216cc6718731120a2fec67488ff17a20a4416d863b0e0a096c22f88a0828328cc52190c92062284c3988905190e23fc5f188fd1486291c327801b0a5e05043a381e912d2059c024422182ea18d48fc82910ee1059e51a81750bf21cc44828bfb11fa24fc52385b3008228e468289f7009a059c04141e98cf215ec01e916100ae23cc2838d4903870b9c00c414194861d6c509864f00361ab4372803b146a25a40a080410091050651a8a390ace05fc682900912de27dc00c8427009a0b148ab4083920e30b447e87730906133c3e687ab273e0372020cb3b0ee6148c72e8f0d1fca36a415e814c8077144433c87188037006c01d859f010600ec010834109ce006c29a86af07ea0fc40208915118a21fc2cb81c30e4a146c31981410969070e1fa834106f2137c3298316828727b4273408380760d041fa801b010614d20a0d0110ca5034633e8755098a33aa041c4e707e215ac02089150972170c2e0880910fe23143578b391aae18a42998657062501064f584e68077006c01d8d430082020c06840d79c5e070a041c0411b8a050c00d80411b8a00ec4b98acf15c203dc56e808311fe187c54d8bd124f20884384802113120d9450881af229e16ec214889505fe206c0a0403b8ba2010401d80d195ae02a451f403b8082371401d80a9850a372a01dc01b0082371401d802113120d9450893af06f20aca01dca89003601046e280f711fe4e1447e877310222b3c5708973193200ec0548a5f05f236347f0867d0f2e16dc2dd89c5112a4d144d280d6815300ec00d80411b8a07a4808913c807701046e2803b01a1010602085d081130cec24880b70bca168a020c7090bf2006c1a3822d05ba01044b18ad715262b4c568872f24da330c2e188ff120a23f44838be3000e321c4678773185a344c2e0874d099e01bc26885750906064c3c588ab10761f449cf8089075a0e641b892cd05ae11a4218804f06b2158a044c74d0326022415c865d086616bc2f5404185ba08b41a3801b067a02a4020898906ca1f3c96d42dd803608b41a385f908b20c3439880a911fe241447e896315ae2b4c5688be319d2233c3b980070b86344c2e0926d1696120c3a58193106e0cdc1d6839906e24b340bb865d0e06201c10c82dc866f02247b38404861b006c1168347004226241b292db0b1206ec0d78579127a01546ce923301f6032428d865f173e109c1f984850a0a142c00c8b7900ee05f44ce40a98152088639888ff17a22c3447e8773120a233c4088e5f15c22b745bd874d26021d2c30f92790142064c2658221066e39dc41c422d868e0f841868347003608b4020898904ea1cbc47f82b3000e406c942855085671cbc47f8a9b268a2b848a78a73262e1c2c21486b10d661c3a116c01b061a0d1c0f480a9045a01220f4c0d101521cc447f938510222f4454d934504ea07a2068c01b0e6223fc5e88811005e23f459d8773173202a454d934515c2453c55c8a750a721c2c9148fe51f660344159430d868e08d4186843d15ad)) (q (ReplayFast.packedGroup 6 0x9762bd802722c21ba20b1cab90bbe3c3429186d3004e407a017c003001a00bc39888ff02c606a600392d482c7000c39888ff00361bdc39888ff17c6116c5e88b0d11fa1dcc48288cf0bf214bc0d482470c3e37cc8fb825d00ca0ab412986ad0d8e2ccc3a381630ee2079418882b7099d09765f1845b030223442da804884a71d6c37487190e3614240e142478f321cc20d4c73111fe241447e87730982187c4678df3000e299c47f8bd1161a23f459d8773120a233c024815b8c3e148c44a82ff02b500be0178a3082bb178472e402f801a000c520873111fa284c47f8bd111ee2c048fb902f055e28bc0178a330036159c80486e9142624fc2fc80030a5e1d6c03282ad12d228d44ef8d0513ee020c0b186c701234c1c03b40658eb60aea017c00d0006290492b902f003628e45198a130e6223f459d88ff17a200bc5c483f300ca28d4044c0ab0091019659d857b007a015c9b384271b0a0122017c73111fa241446787731be6028447f8bd111ee2cec64386f30bf2078c0178a35086631b43d98247094900be46780a123ee2f8c49f827d112a00f44fb8fdd001e234431883890e8d003e39483091fca1e7c09a867d1b0a21b438b849307d100360018add0c3e28b4523873110ae23fc48288fd17a220444678773014237cc0068ae10002397c5a58bff0f3a064c41c400d948e28b456e9155171212b43798a7512e60034725884a801b0e0c43a40038092000c007800d04261abc39885a904a50036007800300ca25cc56b8acf0e6209542ad85d311fe23f436986dd1022224c3b98b0116760974120800d153624042d585a71a2e173c3d789850122297a006c64f08b218146b88a5f1572308c5ef85d30a460034760400f80ca1cc447f82b3000e29b4007824100060acc2d980650e6223fc5f18d130b6a001c47e8b3b16021dcc4828ce917a2156c2fc801b0a5e1abc0d48f2100da120c3ff82e10dfe1d549ce8a6114ce09d4524400f8566000c379802f00ca006c182808900061bcc0178305056616cc032873111fe2f8c68985b511fa2c043b9855b0036258c5128465001e2ac40bf856718d6057452b92e105b2351c2e7400f8ee6148c2ef85c9001d022639888ff17c6344c2da800711fa2cec5808773120a33a45e8855b0bf214bc35781a91e4216cc24184650ffe01b404482e1143e1bfc0bf856718d61d540ae939d142902261cd873111fe2f4479088fd0ee624145fd889303d63cfc8ff8e9b0e4a1c9c3eb80890b9d01b62ef8f3b00d90ace5448731056623f459d87730bf2006c16b8ab9134209d452f830394ea0b765808773074622dc3a742d79cba39fc1d080fb06a2362a159c00304bb1bcc89e415da0122c840ae406d8a46177c7868e5d085209742e48e7f0eaa244441c402f8bf2000c032801b0a5e116403681a91502006c2978065000617e422c806d03520acc340857b005e28241bc8a5704422ac43998c9f058901b60368a88844305fc2248c6a80db006c0018ad70e6223f43b98b0111fe2f442ad82b30d020904032864f0a5e00bc508837914be0be47f0939d0c9a173c0368220858b177c668406d902225cc3d780d300da3b7c31682b78f6a2252159c4590bf2000c3798065003614bc04082b314da06a639888ff17c6344c2da890519d22f442ad86af1e4216cc2688483099e200c439884909f63504675870503d606a2159cad700061cc447f8bd100ca28b48aa8811003615ec297806d10ae398439383f3067603242a1406d8bf21ac4359806c852b1cf4399425391fe2f8c8b142258e6623fc0038a6a844329d4105c3a32002307c1818668823f2ae452f8a1110be047c4d741d18e66045647f800714e1003e59d87731fca2dd496640038092003c5408003001e2b4c56b8213003604540f78ab0822b1d6c56b80b72192295c2ef87331b2623f41bf8b3b0cee3344504400f801e1cca017c01b022a24f402a81d126ae04642808018801f003c00188fd005e2a142ce801b028207be2b3867b19961b943f68f3319ea42bc03f81210abd05c653b804114f50506327811181be29ea017c00f00ca23fc003800314e20bbc33d802f11fe2f8c3278111177605042d4916282831ab43ac411191fa16a406f8aae805f23fc5f1845b0b6a23f4003881117a200bc0888a70824f037c55a41118ee6006c177875b016e1d1c2d9837f090604440bf8567024e17342f185e50abe19f43be82ab0031049e177867b0f3a1d3c36983a1208233d410592d7045e22fa088c64f14ce037e59d87730a46177c7868b751fca17240a640b78cf61ab43729040801f2a2439988fd15c2000c8648a5f0ee6006c0078afe801b00344c8400f95c2003c57085f911fa19ec32782b31536010455c89a119963c3c29d400f8cf641043698731105e29d2001c06500062b5c512840b14d9000e032801b001e037c327852f0e6223fc0038a170b6a1cc447f8bd11e4216cc5f1845b099e212426888030fca119424188fd16021dcc4828bfb112620440f58f3f000647fc39287d7273a319c33e80b70bc613243ce40df801e0194516915510ae1cc420987270c46188447f833b112e12ac39888fd0ee623fc4148a2d01be0e0453a40df82e225cc26884650ff620d435e8391016e049c1be874d056e09e2007c065003614bc00780df0c9e1cc447f8bd1102200bc0a08a1881bf) (ReplayFast.packedGroup 6 0x1b0c729871d19ce0fcc2748a9b239e11820c3c0bf00b6061c6c581e183522b3a0c3cacf030e105c91081cb874206a61e48048830f1a1c729416d91fe001c47d405b801a016c0e041598d5a4a4a004c57b0a2200248b0803d1e8206e402b85f709c21b1c4b681e080b70034273834107e205b402d85350d5e0e2c25a856b09720bec8b68007070a2454487892111322df460781e50092148c72e886f0f061e143fa80ad82b2333a02dc00d096a030c1f881870092177c05684b907e2139c1c2824d2526152c02d81ca815b0d04273856b016e02b20c3c00d096a0fc41a083b3030e12e4273861f05f63fa448a827d10dd061e0068341076612d427386bb0d7206a40c341e18eb615ec7a085110012458401e898f03721ba402b87e7238906a629185df0c3e0fc4273856b09720bec70285b51baa1b7c3bb4187801a139c1a086b90d76187c06185f907e2006c29784b905f6001c4658921193602840d4857d125e016c402874f030e210c2a3865a835300341a084e707e2006c06184b9000e232c49080a10c3e326c35c86bb0d5a17e4297903b09be10cc32d818789ce0fc425c838505f615ac3b88f3502d220145be884322be16642928527039a0e9c33f416d8036030c2b3800d068205b42cf853507e2139c25c859722da09d448782dd0a9505b60b6801b018600341f88341009212e4273856b070a061c44c83b303d607bc2be41878c3e0bec1c28fe91132245448781ed03ca23144378b7d23f2061a0b6c01b018600341f8834109ce15ac3578535009205b40f780ad8afa12e40f5800700b61fa449085b50e9e1d3460f80ad0bca3a3433e416d801a01240b683f0830f14a428b416d86820ecc27386b90d7615ac2da80ad0972187c00388cb124237cc05087771d6219f2061c00d018607020b2c45b0b7a042e2df84828197139c1c2824d252625442a540c3801a042c1a080cb0b3e14d425a86830ae20fc427384b90b2e001c12688891242152c66a8fb30e96303c118867d0c9a1b4c33680c31dfd04ee25c83f109ce09344a290c90a95042e00683410196167c1f885710972139c29a916d000e250448a8813124215f4462827509ce090c357854b19aa3ecc10540d7918a323431a8633099e07941fc87b506a621ba065c00d00360d0406583b307e2139c25c80071026251433d90c91702152c1079000819715c4297861f07e2139c2b584b905f6001c1c288cb124237cc0508cd50c9a022c33e87ab0ff6030c06587470cc6226448a890f1dfa21bc5be915f02ca48c2065c5bf0159030e27383f109720e142b585bf015a1d1c3318899122a032c0f688c507f502b635d8186805f133c7b382b916b2035a006c00d15ae1ccc0b68a3e801b000c006902f0e6223fc01781a915b900be0178003001a1cc448288cf11fa1dcc30f8df30142470400d852f205e0c4c937879d0bb6161c2eb82550cb21d3489292d5048202b41d187d2801b003402ec6fb14650036006805d005e02fe2b082248177187c6f991f7147a2f445f1833d00fa28e42df88e700df01bc68b87b310ee3e9a02ec02f147a0174001873111fe2f44586800d0b7e28f430f873111fe2f445f1833d11fa1dcc48288cf11ce3354518405d8622003601780030036291c56e800d00ba2b7439888ff17a22044056872920ea241446788fd0ee6028430f8df3160220a45678a7519aa161c04587c90ff602ec52f8d8b2002381c5ef821d021502ee56e873111fa1dcc30f8905119e37cc0508acf19aa022c3fd858711fe2f4440880ad0e5241d42a28241120e30b441486f30a5e0cc41318ecb10d609e421383e5168614b450880bb018602fc0f0813b06fa0dfc0d283a10f49098e2948262815b2b7439888ff0c3e131c53a405d8e62241446788fd0ee6028459d88ff159e1bcc55c8c3f00ba14942938a750e62241446788fd0ee6028430f8df311fe20445e8897319aa1e0c38b81e5168e18dc25682b280bb187c44a842905fe25cc55c80ad1fca1e7a017c00300ba00bc81783138e6206a447f402f80ba00bc39888ff0dee28ca0adc0df11f900be189802f00ba000c00d873111fe2f4458680490c3e1cc447f8bd117c60cf447e8773120a233c6f98907185a2cec580833b068a16d40ad88d11a2e17949ce874f0742063c533856727361d6c4fd8a4902760adc064922107d614fa1a2c33b14610cf635d8747052218d219dc731064723f43b98905119e23fc18dc5b5062f2f8c7b5861f1be647dc46887771d610c4e02e83118006091c520430d8036019417787c7056e02144df81df006a33cc59942b78ace157403f860d21f1098e4088bd10c3e25cc09a864d11b60d4c44a90750f6a079490d8b3282c7144481d80a30d5a098a02ec003148e00bc00d8a8915ba1cc448288cf00ba159c0b18ae11cbe3174979879c82c7019454d80490de62b7430f873111fa1dcc48288cf1be6028458088ff10222f440b18b330c6e3a6c25682b30bca1d3c1d38a74856725cc09a864d11b60d4c15941638de62f4456e861f03be0adc8fc8162856f0bbc3ad939d0bca297c3a7801302720e84362839e82c707b40f28bd115ba187c4b981350c9a236c3da86bf112a213c1a9405d95ba187c39888fd0ee6241446780a111fe25cc55c816315c2397c62e8b4b0f3a064c02e41638e6223f43b98b3b02c60122159d0750d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x34e2098c709006a03fc51c88b301fe290400880a9025a00d451c80210662056c01e8a3481ff02a400889890e12082c072c75b05de0044010939b037642f409885090d0e006c2bf861c815302a447140bb903a207c2e78165122a243c62a877327321552054c03500221bcc38480a9127e28f45208dcf147202ec51f81530f1e27dc177868701ca016451a826f08661cbc3d98d39041e442c48288fd01fe233c3b98b3b0cb617242ea40e5802200d40548a4102a61bcc05d8a3f0f1e1a1c9448a3d01ca291a0a9ca39147a373c0088021066204b40a9815b1469054e37980bb147e28f40318f63148d02ee523893f0e5e23fc48288fd120e233c3b988b5017502a601a801100420cc41b281530152280c5038a0b0bae07fc0ad89fe83ff00441b28a110d86339c072c5b9131902a600880210e12054c4c480e50946262407280a883bb23fc0038dca81cb018c34382ef0d86394c49686470486107c8f280e503fe2114628828126e61ba446e831c82a700444c480350e12008400d81dd02a6082a0eec36506620774134d11515722b740ad8a9a83bb1cbc47f800714de0cc40ee42298a562a420eeca67231e298c0adc7b30dad054e349872c806b056c0a981c107e20044010805307960d842be829507660d04008802100a60fc41e583610afa139c008802100a6006c3b080071196019402c803482a7056c00880210e12014c3c7815314820a54523893f002200840298049147e1d84191872e82a700440ad87090eb60084029878f05de0f5c1b28a1103ba08a40a98a051319054e34390e902a6202a0eec15b0e12019400880210e12014c02c878f003623e4465876106ca282c5048a11006b1d6c17783d70dd20adc21389bf18ae083c1868269163600d448b930b0d55056e471804903ba0124008815b06ca281c2d48a10845308a4710431d8d861ba438e43118882111485e922082b7056c11342638b7e3354473420b8e5e23e447f415b80221c245e3802082432624518406b88823652008c06b0242004432780490de6060c399815b157216bc54e4205a0ce2ae20e3c263146d05c633788f32146409c993848f00321134270909f0c25038609e875b037640fc3de866f11e6006433393270a1208dc226871923ca1b3c07082e480d7016c008820b0622081402d801105a60484327804900d61bcc0e381c1225a05c447e43139aea39fa188c05b00220a5e864820a83ef29242068a2e81231b3c0484047808e3c3457e8a668243016c03580110092081496e866f129e0b4c2b38ccb052e02642f784f30abe016409081f704150a5e337894f00323bec105420580d60a5c0084087950629ec1a28a7680bb163402682171ee61972008c0110382004425c84e707e2001c44483b300ba0124035820509be0c440c185ef03661d6c043420589ce016c87480d58b5e0fd2008c01115120044519840d14c2004602e804900d6004452380d5267906ae0d9875b0a220d4a06aca4103661d6c02d90e9146a0d141898a38802301740358181009217e402d862b06a20bec102840d12e62b74555851d00222a6c1a28f531572189c2d880d50efe284206ac735120e30b447f881101aa461465a831d07fe0a4424184d10f9a1f740d587c103e10046102840d03661d6c28883531572177c17d835907020e0c3ad81b30a220d4c55c8add17ee2aac4b9803d1e52186450881a10d8603540088a2d0e6a16b447f88fd08ca20444498b3b07362bb43d185dd09210d663ad81b30a220d4c55c8685155600f450886c31f92220a102c1b30eb617e4874840d15ba2a6c1a28ab9134208121a8ca7506a20cca1a9c5ef0ade186a1a8c1b30eb6016c87482ff062717bc043c5670c2d017602e84b903820124043818387ea16bc273408780b601ac02483f1010e137c273800711120ecc0c18311815612d20c1c06b0eb6016c18880878d0a02fc0e0405d809201740c18313148228d40438a3886270c4c1a3cadd15722a6c1a2cc3501550c4e20682ff94de299c0438a628307060c51981831512060c02e8049068a4524024806b00b624a406482ff0f02262c18e88050ee62df44c3859b223e298217fc5670a76107c767892912e217b428c82fe83070174024806b00b61d6c0c18a4706224cf20c1c05d009201ac2fc805b062625cc56e8a7515360d1c555851d0e6a23fc47e890710222c0461685b1017e1a1c4b48a2d055e297c6828a1101aa4614026883f07fe060c4d143478eb60c42189c06b00ba01241898345881a0cce2d78a6486271d6c02d83118ace24a429d8ecf1186146420f82ff893a1b0c37486ab20fa457202ec05d00d6016c34280be856708bc95c429780b619bc30886c325320a5a14ac75b0d0e0bbc1eb80be84fb001c490881305f60e8c14d8d471b1e23a20e3c1c726de090e3438d22817f1b0c129406b91c601ac53f806b0ac22a22035c2430ac2012463e85610092016c05f873311fa1dcc5ef912505a601ac6c5420b8c22240c73540bf817e082c0e7426391762aaa105c20b048728f41128ace841702fc1998dc9081a391a05fc0bf11c507ae47e8773231e251c5378a67142e1d3c2e48c5b0d86339c53187b3114620e205fc0bf128a23ec89241878cfa16f424140bf817e28cc05f8a89052a02fe1ee82ef00b61a1c05f8add030e4454399890511fa321c3b9874b0da6) (q (ReplayFast.packedGroup 6 0x4c49ce815282cb344c2df814282a73f846898d8714d6050e64c8186827b0b4c5af8ea3041e1b4c1a1874b01f62492098c8ff000e00342108a48825f0be400383a31d2900c62ad85b312e900be52a8a4d09f227444e389d8805b23fc003801114e10036016800d002244f2006c02d148e00c4508836500222b8456e873111fe204453a8c4d0482241c61688fd0ee624144678c8719d20034315802f0bf2397c3ce874d15fa34ac0c98d8b025e2ae460781150b9e1ff44388137094e13ea097c74d0326173412085f9025e2a6c09885cf01161f2c3fe87e5273e04dc8f78fd0826325cc26284c3099611848c484ad0d8104be2b783110ab900c6008802d227a00b453a812f00622ae40088ae115ba00bc09880211b162d2a098c2410662039c08a8a9a825f00b40188ab915ba2b5c30f8a4705f6004472f8cdb0e5e241447e88cf0ee64c042a3874a806300bc008802d15c22b743e780211ebe297a016c02d14820a14537402d805a00c451841158e5e23f43d987731a560a3a018c02d022a24fc02487c30e5d00b6024803106ca0d8c010802f005a04bc0988c88826f462417087028263262400388f901ce0bfa097c2850eb900b60088285235900ae015802d18ce250a057cd130b82170c24140318062045401ac731127e27ba018c115005e00d4018873111fe20440038c5f14de285c533812f14921b54057412f8bf20cc409b4031806a003408a802f025e091c39881310b6623fc48288fd0f022f8c4088007119e2c0459d8cdd071a344c62f8a67149200c4267852314c60ebc87481c682630cc401a8115005e17e409b412f848200d408a802f0bf204f412387810e6204bc09b838d11fe241447e8be3102233a43b98b011a26317c7568d4702621b547f08691119104f62fc8331048e04de39888ff120a23f45f18811000e33a446787731a26317c5338c0f0daa2d2c3ce85e910723d9c15c86590cba1c9c219838d080900d608a802f006a1cc447f890511fa2f8c408800719d22fec46787731602344c62f8a6f142e01242da85b3090604dc3c08a4904322f3c4f9818f100e0b6433e41378b66120c41b85f906621b545a5879d0bca0eb44bc8217066e13ac22e865c806b04541208049006a091c3c087310b660e3447f890511fa2f8c408800719d21dcc6898c5f149204c636a8fe1026d00d60248115005e091c2d985b50e6223fc4088c5f17c6344c24187ff11fa1dcc48288cf19d2001c120800d0c561b545a582e10f3a0e84381875d24420dc41ed821b006904be3c080110e620e3447f890511fa2f8c408800719d21dcc5808d1318be29247f09173273a1b543bc812f026d04560088a430217045439740898bd20e9c3a7403589a2133c3ee810a805f00d4523802f14220d94044410b83e23ff43804035802200d449f8a3d148204c452140ff8022465a01ac011005e00d41b28a0d1416281c49b88d50ec100d611280ef048e1b5401a40ef80220742017c0ef002244f4077812d01fe1a24008802f147a257c7278ac91596295451190690f3a1cc45a582f903ce02bc0c9890511fa0ea41c688cf0ee61974217870d0b661de2017c689002200bc49f8eab148228bc5218a130f3a36e45a585db0bb224141d4867d19d2252403d810a805f1a2409e81430daa366c017414394b2289c17c873105b20e3447e81e70ee6363464c85bd1c5900be34487310daa2d2c47f890511fa241c3ce8be319d2233c3b988b50bb617642df8d1300f61e4c017876c827b1a240088ad912d6296c514873105f208645e7890511fa079c1c683ab0752233c3b9842f030d03fe0778945024203bc4a280ff14d504ee00891a281ff0044077919724ee1b545a58d9b0742386c89c40ef81de04b407f413789061e443f8870281ff0044010813701fe362c56e8b4b15c104de0108011148228bc5218f5f146103fe00880ff1c9e29ac14d8a5481ff1e04008802103ee10343c9873314de29c447f890511fa241c36a8b4b17c633a43b988b5071a01ec689827081df03fc0778a3d14820044521893f0263235451840ef81de03fe008824101fe2a6c0d791150d3d03fe56e801115c22b3c3978e450c0e1a7c482875f11f903be0b6872e81c316a453540a991fa1dcc8958905119e33a43a591130326444490e891d155e0a3c21987a08113004472f8acf006b09540244011802200d40548089006a0044010813d0e860384072d1d50bfe0fc2070c011004200d4044813d0eb603840dd801b207e07a42bf89690b0a0064284861c81531c2437285948113022401a8011052e0082044c089002200d401090c90e860fc41b085710662006c2c9813a8113004401a80212192262481840358022008405480ff07e203941e583610afa070414a80a901fe039401a83b301de137c25a83f109ce27b4444808881df006c1f88011079607041b0825d0af9039607f81c1006a03fc25a8011004202a409880e5026e25a407783b309be0fd41f881431112259402440ef8eb606ec81f857f04d616140a8801901de142427286cf238904de01e80a8826302a40dd80e50022008400d857f007a25a4156858502a20a9412940ff8152004401081310f1e1c2414a8011015204c4384878f006a03fc51c89f71482006c51f92570e5e241447e8c87119e1dcc0508c9b116617e400886f304ba28d421987b3026e) (ReplayFast.packedGroup 6 0x24146748811081a1e4c3c081f713f6299c8a58c051a8e2c7c4e48d8913e6022c33e820f1006120c6b782e1119100ae0068003005e004409d802b127e290c51c8a2f0e5e23fc47e89c911261dcc59d8fe11a6e04d4436813d0b661f0c72e81c9008504f6008802b148600340178003027628bc51c872f11fa1dcc7f089c91a6e161c3e4864d0fc62c0447f882904820b04518402b801a000c09d80ef009200ac4a1873100561f0c524413b84624c6423990d1164104de2e18066805f004400f800d005e008409589890f1e01f469a8a308257003400f8421006b006c018c17f133d00be01a80490256012401a802f03ee00ae17c8731071a23fc47e8be310221dcc5808d13005600c2098c6b705b61d1c14889a6825f13d4255818a825724fc090c25b0e6100c67f0939d0061047e33a81f321ca1da2080c7c30e6100d60178011003e290c52d80350b5e2a9c2b3812f14e100d60088a430a8a007c2fc827d14e100be0178035001a000c2108011009204042d7914c820b16bc50041018092003400f800300fa00bc21082d30ace05fc8048731003223fc48382ab17c6001c6168d130b6a27ec5318ee5006217943988907185a00c48858f13009a285a03ec42124e100be0068003084203fa00fc00d005e0084001801f14be00445708acf148e25cc03e8ab9222a1ccc47e89070ee62c0459d9381116a32647f0874b0c9a1b4c5ac812115362bcc79d8f4b08c604b40828c9d023e149c33a81011459048655c864f08b20b4c55589190ede4c7203ec011003e291c0178a5f05f20034010800315c22b3c327854500fa284434b890511fa33a46438773160232647f08d8d0c9a173c5ac87fd02422a6c7228f371c6628b409b86d321be083c4f9833f02662474480412180221a5c47e8b010ee600840018a4714be0be409e913c80fb00340178021003e297c3978acf11fa1dcc6c682fd0ada0c0a017c011003e291c0178a11183623f43b9800d00fa44544c2913c80fb004400f8a47005e284400683650006108489e402f803e2b3c0088ae1005e2a6c3978907116a23f43b9890519d23914096800d193225e403e8ab9222a3d2c61f8af3030a1daa03ec011275e44f2017c01f148e003411a800d003e2b3c0018e9305a619cc55c89d3155500b62d48f00803f007c0168021005e01f4090878f001a26ec69f4121803e00bc03e8011148628f449f812d024228d4480910b0b7a16fc0d2818512661adc5104121805e00b4010800d06f240c2017c02d041600bc1428a6a805f1cbc006802d00420d9411a801f024100b600f8011001a000c39988ff120a23f44838be319d21dcc45a802d127e28f4521807d0b7e17242dc8a3705a628d45798d1702861adc3a3828d191d00b600f80110e66241c61688fd16021dcc47f881117c60034001802f1dca00b40958acb14aa281c55782f91fc24e746078d890b0e19f43e880af273e2a8476e82d30192136429e412b8e66241c6168ee511fa2c043b988ff17c6000c327813105a604ec6898c9902a604ac48388b511fa1dcc8ad8a4d0b921e6a09dc0110e6623f459d8b010ee6296c5069111156a0be4602939d135e088c3a5413191fa2cec580877311fe2f8c008818f1c0100b639988ff000e29ac017800d0022007c001873311fe001c0988331120e30b477288b511fa1dcc4828c8719d22f8c01681870275054e4ff8a030bae1cfa09dca0d152e28a48888ab5009a1d3c2e48f151e2620e2017c01f00221ccc47e8b010ee624146438ce911fe20445f1800d000604b40178165005604ec5658a5514462abc68982f91fc24e746c38c0f0b0e19f43d680af09062a841698a910956129c376846b049e092c18f8eef13e504ee39988ff102200ac48388b511fa2c043b9890519d22f8c001813b05a6054c095816c827723f4580877311fe2f8c09d818f825646f20b2c73311fe001c535800d003e000c399802d025a048647f80070242251c0b2412180220ad409d402f803e004439988ff000e23f45808773120a33a44088be3001a000c1208121026200ac0178acb14aa2a445578d1305f23f849ce8c0f071a022c33e880309060b8435a8314805f007c39988ff102200340018007026200ac0968121048223f4580877317c603bc09588fd0ee62414674802e82cb463c39f8a6282634c645338a6b0da6366a090c733001a000c016c2d303b9007e0168945024200b44a28a31003e1cca095cfe1273a059200fc02d128a29ac09588fd0ee6007c0988907185a3b9401688b5120a33a447f8be3128a061e64c8d1313f6285c53184f91be205942ed879a826300b407f401f82560034001802d002213dc16986731d461124369866b0e9a1d2c16783a10b9a04c40ea82770976065400f4131889219cc64a83ef0ac904ae01689450e6604b4006800311fe241447e890717c620446748773160222d4098802b0256054c0b68fe1273a0594535416d94aa285452684f913a227646f8819302c9054e0088acb14b628a42df82f903ce363460289d4826323f43b9890519d223fc5f1812d002200345359197142e251c7498a6309f21cfc6f885db02c900b6006802d04ea0082016c00d0022000c210802d127e28f45218a2f0e6623fc47e8be30ee6363464c8fe10b9e1e9c518402d8e660034001842111fe23f45f18811000e1dcc580802b005a))) (q (q (ReplayFast.packedGroup 6 0x2b5c3988905119e23f43b980a1159e335430f8df30116200c3268b5917f623fc4498bd112e6008436a80490ba62f7c1d0834b041e3da4636804d1d3a0dec21c8f190c6e33741f1829306e61452010c73111fa1dcc00fc5fb16f5006e54480010e6223f43b98049066a2f7a008c73111fe2f44586804901c2084c19d820c801b000411e8fea800f2a0c4a58a8114c229fc39788ff120a23f45f188cf0ee63dac1314003861600063d4801b001a00840018001000e03949bd857c800f0004001801100360034010813b0b2d00060018001096a004400d800d004214d41f884e706821abc00f83cb01ca15f41bc84b909be001c8b684ef1112248448a8fb30092177c2918e7f1e761f14413401f8022000c09685970006139c008853506821abc00084b500360034010833107e209041bc836d0972137c40e800709de24847d980890b9d000600d8001001a0084001802b00fa108400f402b801a008400d80350001006e00183b30002004429a83f109ce00bc1e5802b096a01b41fa851b0036137c25c84370daa0bec00392751112232c49086250c4e352c7d988268037000c01783cb07e20004015806d07ea004429a801b0c56116425c83b3096a146c21b86d50ad6139c17d8007111224842e08fe50e9a0a243c18915108e21fc328840917f900ae001800109ce00ac215402f8022000c2cb8003076600bc26f8051096a10cc0088535025a1b54000800d00420cc41f8856b09ce0904036836d07ea207c412851b015e10dc6728915121e17a44668773115a022a028c0110002003401080030f9e165a017c0010006004400d800d0042039c2cb401b800600442cf4001803600340108001000615c400883f100a212d401785968037000c27380110a6a0d04357800d00020fc40288683003603942be80cb0971006e00180510d0612d427380110a6a0d04357800d004200042b883f1025a006c26f84ef1af21b4c36e8597066215ac273824104620db433684270175006e001801b001a008400080110aee165a028c00300020034010805b01ca014202dc001002200340108003275e165a00fc0e50af9000600183b30022167c00181cf0022000c29a86d50ae20fc4273801f0022000c29a86d50ae20fc427384b9000e000471d88e51242137c3a5891d0e99014613a857c801b012402d800d0022000c1f884e70b2e12e4003892100a212d42ef8f0d049a1b4c98c854a80a3139c00388130cea10842a5829b17924002006c0030a42000c006805100cd01b60018067896a004429a83b30daa167c1f884e70b2e12e412090e9000e0a6c26f88cb124210cc63780891f66303c1044051801a00ae2b380030022167c29a83b30daa0fc42738597097243a4003829b1242152c3a5874d0f9e17341d0855d2442112c20b86f50a7d003600880030b2e000c1f880c3001a00ac34184e70ae212d4017854b049a12e2017c4e7263212e436985fc8057139c210854b1032139c36990df041e12e41b79000801b000c00885970006004429a83b30daa15c41f884e7001a007e25a81a319250036001857109ce00342dc83f4801b000c1d980110a6a030c71d84df0ae213e412086d507e215ac27384b90b7e001c47289210d4a462403d8fb30f21000e006802b148e000c010898902562ae439788fd0ee62cec16b804880070044015913d001a000c00f802b157200349bd872f11fa1dcc0c4401f8056291c006801f00222b84001937b14be0be44b9873111fe23f4408877316024e747f0802f155601442ad85b10b5a19f4241806714224b241488cc080cf19d4799811e80a300ac006801f00060044570937b14be1cc447e87731fc2291c580939d0a8a17e46c588e8805f00ac006801f00061cc447e937b14be159c181402b80560044521893f143500ae0158021005e004400f800d046a2624105813b003615fc08580510092148c2ef80670e5e23fc47e8b75000e1dcc59d8a6d128e01b2033ca9314c61abc1c2895125250146008810b0036255c533921f151a2ac400383850d5e45b44728921122a243c7d988c510122df4024804301a21fd4033805102aa333c0f289e280cf07b41908cbf0c7501463fa88c5070a035c1fd86230159010e1d38eb08057019c015800d000600bc008801f0bf2010c49f8a43147227dc509873311fe24145f18ce917f6014451a82d30ce628dc2e1830f12922f243d840518e66241c616890517f623fc5f1813100a205bc0b9883e8087019c015800d005e007c2fc804280a323f43b98c0f009a04bc028848301fd010e008913900861ccc4838c2d1dca23f43b988ff17c6004404091972272285c4fd8a631a26303c0268051025e03fc24180d302de20fa07fc8fd0ee624145fd87550cfa1d347b3876280a31ccc4838c2d0bd20142033c0110092019c49f81211485019e07f802b009200bc09e873311fe2f8c68980110e6616d447e8773010244e44a385df0b92019a09ec01f0376003400182d30afe25a40a7873101f623f459d80111cfe44e2033c0112272453488c806681ff00ac07f40438022465c0408a170e6223fc5f18d13128e000c22c82d3229a170c187402b805e00ac0218a3913ee1ccc47e8b01001a000c9bd8863145d010e015802f008503be55a8a0d058a296a021c00d000619d412080ef26f61ccc47f8be31a2623f459d8b010ee6) (ReplayFast.packedGroup 6 0x1b547ed400980122a2402880098022006c56e8a7515ae2ae430f800914be0c0439888ff11fa22e444a400980362b5c56e861f00222ae453a897300122aac8a7873511fe241447e8bd1112a1dcc59d800f9066187c4678c9b06123f948fc8d2b0e56003a004c00100362b5c56e861f00222ae439888ff120a23f444988cf0ee637cc0108049068e3c342bd8e5f04c20022010cab914ea1dcc0448add1a562cec56b861f12e6445402485231b0a336c41984350181006e0008011003600845688a6d1562295c49583a316962b4c0338a09011a4b4a010c01b00220084047802100de006c008861f0e6223fc48288fd17a22f8c4678773161a0cf4050833b01610086037801b002200844b38a6f14b22acc552810906020e8c39985b9020e23f43b98b0110450086037801b0022187c39888ff120a23f45e88be31052233c3b98b0d067a02846f9802b0bf202c4017808911a20e242e18021149d02c65338a492232299408480b880571cc447e8773120a233c05088ff17a2187c5f1833d161a00446e58263005501be00d8011009201bc047ca6f14b21fdc559406f8002004400d804900de1cc447f88fd17a22cec586833b25aa299c524808d0bbe33444fd406f8e6623f43b983d505d21d242d48d2480cf1ccc58180ea805f023c528401f800215ec0af401b80364b4c008801b14da01245688ab1068a2a4c109857b0bbe258c398879d005e49b4004c75b0011006e008801f0036012455989670e6223f401ac7c301bd006e39888ff17a22c3400d801e80572abc5509353026d007e198801125aa29bc4a38a670de6187c39888ff120a23f44838bd117c647dc4678773167622d419e80a11936007c0159119026e2992015c001066202344fd815d0091007e533894714d6463c61f85bf00de20e2008c035003e00442a28add14ea2b5c0158aab14be187c2fc83010e6223fc47e88950a3a023a01ac01f0a8a00d42fc80b115a229b44b18a570e6623fc47e87731602019c047c3a306021dcc580808f130502c601a85f9003e00442a280b1154a1ccc47e85af14de29641d183010ee62c0480a808f980a307c04740b181621cc447f8bd1161a006a058c011015b2814532408f9a8e1de200fc0ad00222aac53a808f15122b5c56e873111fa1dcc0588e5f003d02c656e8ad70c3e1cc448288cf11fa1dcc6f98d2b11fe2f444b98053016215bc0d5804923fa147402185ad02c619f402b936707e618dc78c917f0526120a058ca110de62b7456b861f0e62241446788fd0ee637cc64388ff17a225cc2fc8a9b268a4b045f681df0d5a04e45168e691cc6078c25482c709fd02b60568a81015a2a0c39888ff17a22c3400d8a61015b00449698011015a0a7a057c0010d1e1d6c1eb86ad0dd21c7a056c73111fe2f44586808f002202b400d80010c3e4b545328053027e3fc402b812503be2cd45c48a6307e615bc8fe9366815b1cc447f8bd1161a023c008801b0002187c47f8bd125aa29943ad868f05de0f5c05886e92182298a047c011006a128a040d0bd069500d600891070022372c39888ff17a22c348bc801b86760122008c011003600d456e8a7515ae28b40408a5f1b164762040c5670e62020403d8a88810323f43b98905119e2b7472f885525e61d2a03dc75b0ace01ec46190bc80f70004347856717220d2c9d48075004a45444aa807e806b00d4028c051009100d601a801b0e6223fc5e88b0d11fa2c043b980110a8a012403d87c30086019c52c901506022bf42f18c05029901ee000804911fa1dcc48288cf17f623fc5e892d514de285c536807b14921bcc04680a1100e086447b8181035627ec3f5825914c500d6024803500a3014453040358002004402485672012006c39888ff17a22c345c8807b0f86020401a8ad88103000439888fd0ee6010c47f8bd1161a1f0c006890517f6159c5c8833b1a56201c5128ad31412173c3ad868f0ffa02041d090bd0e9a17b4369810d0c3502060008ad306964ea410780751ed209240268a9280f700042b38b9125aa00d63ad86c704a60aec156401b8022006c56e8ad70c3e29d44b985f90a8a1cc447f890511fa233c3b98b011a5637cc01a8a5f0602260c8008d47112a08744cb4035806a2a22036c00103fa07d415f405b80020bbc0468567242a08ec606850f004a0c640d988c3224e402c042405192962a0c19d8a8080371cc447f8bd1161a23f4580877300a200442b3801b0092151402d806780860cec4038a5722ea0c041d1900100163374094405b8ace0b7452c40518022159c00d80490e6223fc5e88b0d005d00d6000856720124a3404b807f0032031c2ae850308964734030402f8f860004017833b15020984569402f80022a0c1308ad88037000496a8a6f14da298404682610a761cc447f8bd105de187c1f98f190c6e1ab40ef903b010a3d5c107923f011e2dea008c5450022006c015c97315ba29d456b8acf14be362c30f8301043e1cc447f88fd10521dcc5808bdf0e9a307c66a90011c0e022c2c3800b02521fec3e483df014e3bf47d6401b8022006c024873111fa1dcc0158ac704ca295a015c73111fe2f4458688fd0ee60cec56485d3202900860b48d3c803729bc4a38a4914d629b430f873111fe241447e8bd117c6233c3b9833d1be636341ab40118a8a004453a8acf003600345088a2d15ba)) (q (ReplayFast.packedGroup 6 0x1f0c553413b801200ec74981398e6604de47f8b9901320124099d30f025f16bc3e18a6482531f0c80d41118002106c2238d2902260b4c4868feb072a275c85c4055a566000201cc0010a2219e42c48055007243ac28384430252038c0a4403b80760024379864f17761ccc47e8111009104ae00082c900ed04a647990950031048e2a688df036204640a580e30203110c3f64079846223ba01dc001001201e4080803f0e6623f43b9803a8243009c4ae920c8077047c3ad810b0dca012401d86c7037216bc3388a6526d6293a08fcafb047e01fa085c00103d2025481d41018ef6002207fc0010eb60de40f485570ea605c484282ec80f301e408080ff0e6623f43b98375130d040603c910500f213b400480010cf21b948648b810fda409c11b84432166024c23a846d0a7d01e600080090cf201e43bd803f0e6623f4483877316022cec6168ee501fe0404083810b05ee19e437286111cd61b0c72981db03b24d94236869c8217042403391be81ff2eec00440798002002433c82d301fe00fc5dd873311fa241c3b98b01167630b47728101020e0424033800100120b4c07f8bbb007e1ccc4838c2d1dca19e447e877316022cec0808109020e22d44828bfb11fe2f8c37984590c9e295452b915b1ed601e42de85bf0b9213f42418c25099a1f843ff855505be21f40998e171429042639988fd16021dcc47f8be3155e2ac4528883d1ed633542de85bf074630142418c1f0cf9041e50389f91846280a080c9fb231e2924533874b193a26bc3698427266e24d207fc0010cf203ac1bf908d1b26143435686e520a503ae00085570cf2237c16990c7064e2004103829d04a1035e8ce8000815b310400040a181ae02b2043c0011fd603c40fd8f8500d7150420b91e480bb000c536833d19c50026004806b15110026004804900d629844a58101150900260358a83009201ac96e80010012314c36186f319ce0004024806b0e6223f43b98807120a233c6438bfb14c2021c50c8a77008634ac63c808b13fa200c02685a900ba3da453f84270caa159c965879c80df314c000406b800200240378add0092028472f8ae101d62d2c12a879d0742362c56785df1572032c1a5834d1ffe083c60c81df040201ac43d40eb801201bc02480a11cbe039412a8ace814300040378a7515ba00241508a2d014201bc024800901d6367c05c80bf068d03ae000806f00120a84516804915ba03ac02890e9011a039c55c8a9b1422297c291890881d700040378009054228b40248a7515ba2b3c2e980eb14be0abc657898281d701bc0248acf0ba600240408ab901ae148c39b8c9f203d034627b80c72229028652f8bcd055d0246000908d167901ce0dd8573029d01be024809100e60284037800901ca1ccc47f8b9901320342072c001136626e420f80750d92092405dc00117ba192c10083c4812301cc050873311fa1dcc02483d50b52393a039c001014201bc00482a10092039404880730e6623f458080ba80e70004072875b0d1e02fc0758071800201cc03881b902ad03ae000873111fa1dcc07280bf0d1e0cc43ad86cf137203ac30085cd0e961d3c36983a10e32190419383c70b5e04b43ed8aa502b62a2a075c00113721b3c07280bf054201168408044813320ac4a9404580021a3c30084bd0932137485e85f70132011490240bf80021a3c15086850182015c05f8073072e491c9d48411217a10fc24340bf80021a1436689b881230004004873311fa1dcc07380470da602440dc839701e63f642a084170056048c05f409180021d6c36780eb083e42340488077055200aa075c0010d9e4204325820300ee15042878093093212f2073c0010eb61a3c4d986cf1372107c8408541097a024c24a864b217a0c941e983d10366070a072c73311fa1dcc59d82e907aa0e8c3a480e701ca000415080ad0b524c22073c5a914a9039600089b31372107c31780d7800226cc489402b8002107c20b86410055030e00086cf17b902b634280c10a9e015c49380010182015c342908d1372491c208848d200e02b432240c180021a1427840a18a8a01bc39888ff11fa2f8c3b98b010142012402180c1018645cc2f180d306022bf46028e0700163c6c2e7864d000a03f428e886709a60532069c9430f86296a061c00900de1cc447e87730142012406080c301961cc44838c2d1dca03463e1930e80d70004065856f253e402402b89cf23fa1044035855d090a236424c860b0c1242f490040cb98e21b8a061c4f701860e8406383a322e6174c52a40c7800202c44dc80750696386c1a68125183206fc1008dea81871d345ef8e4e8183000402480a10e6223f45808009054200b405c80bb8b5e2a948ac924e81730004150868f00a63ffc09f8ff1139e049436180bf0dd2190489388d9038502c60008071072e05e459e82f2801723f4580877311fe0e8c0058afc815b1c5412840a18e62002402480a100a3014400040a180120284017c0011366023c71d802e8143000400488fd160201bc15080810b52295483490008103000415089b313721b3c03a841f2102273c496849911b20054040408f936e0002037c0090e6201bc056808f009243a417f408f800229bc8c78cc314e20a840f5406f815a0004004856114d601462b38b91215201d44dc402f878a2fc2015c0930659006e63c80008023) (ReplayFast.packedGroup 6 0x45c73a80cf0002107c84683290002107c8468417012607ec19340cf80024204322864b0a8214ec04989ad064a126430780ce8253012408b8731024f027c2d4895e822f001401d80088213067c8f64041800219bc39c403b8cde01543088e97114900a61a7834d0aca0ec4748400b800219ec04a856d0d4203c408b82f525d217d2002c03b000a002c02480090e6223fc2ce85af005a00a45e888fd0c9e00cc0a287c30082049c50b404180020024005803b0e6223fc5f18bd10c9e012447e80050b3a16bc016802900660514094874706fe090408482311a7e2f6406b938d033a413c8bd832880672a5c0208ab4805b254c09740298002159c63c8929006614ea005c0050092002c39888fd0de60504004400b8092001496180050db200ec004800b00021b942b3817f17224024363896f089e270c83e81a680173824002c005001600b409c400b800a00b439888fd16021dcc02480290016000439888ff17c62f440a281290e8e0dfc4868152828b2e544c941278006251c0b38a6c80530004001802d007600a4182800500121cc44838c2d11fe2f8c47e80490c9e237c48f80f11dca049c2d981290e8e16d41bf8327040e0a0c3e18ce28053001401d802d00121cc447f8be317a201243278241028a044447f8b9901321f0c0144145801200140778241005a1cc447e8b010ee6012400581098e6223f43b9810901a61f0c1d18e5d12ad042600180090c9e251c53682bd149103be000809504ce4a3404b86ef00ea125c35581d905023fac1614005801200b401d8005060a050c02480ef02120cca0a1c8df240e0d344bf814301f103be0048005005a00ec182873111fa2c043b980490a5e051400580030e6203bc4a38a6d02ce285a0a2c00111be481c48f897f0126050e37790fc800b002401d802d0e6223fc5f18bd1048209d4002811102131cc447e8b010ee6012400580ef91fa2c040a14005807600b400482750a8a0014070c0010ace2e44036817f18f214ec02c83c119b2006411790d28017002432780ef14e1001639888fd16021dcc02480090c9e0384069804301de381c00580050f8500b6024803b0012193c379802d02aa00040a2802d00121bcc024803b0c9e04240aac735029b23f42d78a8b00822a7209dc6e50cf60bbc82084b1077104260a68001005a1bcc024873111fa04ec0468b3b16021dcc004864f01be042402e8a5082771cc447e804900760024327813a829b0024041802d027e00b401d80090de60124327873111fa04ee2d4813a827f00044d986e50eb60234347938f22ae128448f828100ee024c24c86aa82772abc0208a908107000433d8878805b1bcc0248083005a04ea099c0010d8e1b9433d8efb129e33d487e80191f424ad2016c00102661b1484686c701060024024802d0eb606e49d483d907621c444d4413380921bcc041813302771cc447e8773160216bc004864f14ca01745274133800200ec004813301061b94024802d0eb61a3c02984a10e3e455c09d832718320eec1a6413b8532081c35581f909b60062099c6e50cf60bbc4a7904109624bc2041c001028a2ed40248009007604cc041803b00121bcc02485a9027a1cc447e8773160204ea09ec00102661b942b3817f125214ec7ab86ab03b62e0433690cb1f8a024c25b8cd920f904ee004864f14aa01745354083803600ec297807b0e6203841098003120e30b477285a90b6a16cc5118a0715223dac04141338cf60bbc0f7894f13ba33da088d01b00061d1c0ba8a6314ca29b42e08403054d03be02e8a5a80cf000470d8ff5046e3024071819a80bb0c04116403b8012019c02e86d9009200ec02e92c280770004004803b00ba1cc447f8be30092167400f82370af623f44828ce90b22193c09280ef0e8e0dfc48681270222199c336844708e211dc454854282231b4c59086fd1e623e4a077c0090092049401d805d0e6216744838c2d11fa193c06b8ee50252049a02ec00900ba019e169804900761ccc01688ff0f6e2e6404c813280bb0004024803b022200fc02e8733120e30b4772813280bb0004088803f0092019c356803b00121cc402e88ff11fa2f4459d85591326054c0774111801200ec03380490d5a1cc447f85af17a2264c0978111027d04be09e8a6480cf04ec01d80090c9e04bc02480670e66241c6168ee5029a00a40a9c8fd16761f0c084414d8076002422488fd16021dcc004833312b2034a04fc5a914d61f0c5654067809204bc09d803b0012019c02b873111fa2c0459d805d013e03bc084814381a61f0c1e68e06821327ec52482c514cd027e000857b0892342c5b493bf0fce01fc2f78b910492497424e86f1013d017601d873111fa0024169805d01c215a416e80d280cf04bc09d800900ce00042bd8681012e26cc20c850b08ae01b425e822b0d5233d2083c57b0441019e00482d30076242c02ec731120e30b447e8b3b11fe2f8c5e888e11dca05343a3817500ce29ac4fd918f1492299c2de8c9d0e4a0172033c731120e30b477288fd0ee623fc5f1810702123de47d9808900ce050c52a414da0361abc495412f827604fc3998907185a3b94024803b0e660024327802d0d3604bc014413f801200ec3988049024a04fc0a4d38f003d04fe4838c2d01c23b943e1894c824b2da434d81251642115209dc001001200fc088813a827b)))) (q (q (ReplayFast.packedGroup 6 0xd7c52f82ef014a01a45678e47000201a456e8acf000a0034508835f14be0d9c51682a10e5e23f43b98fed11fe224c010831100990036000806914ea00140068a5f1b160d7451682a103c2023409c914f03a50036000806915ba00140068a9b007a1d6c04681bb0d1e032c0248aab1572453c8e780ab111222345e88b99190e233c7d18fcb010a28b405180e900e226e4022800107e6105429c80c905ca426c8f24045808a0002051ca9b15ba4b041228c58810b00040018a9b15ba25cc12082a115ae187c2d88976807b0cc4034800d025a2b3c13481cb1c350036060803d159e391c0008113007e00344868feb222a0e544eb8cf1221501a6000800500d202140518049017e26ac01f808d029d02fe0248085017e053c09a80a3017e0214002872f11fa012403486f301ce02bc0a080df156502fe00280a3026a015c024808500d202fc0a1872f11fe241447e8bd1119e1dcc586810506ce289c512831b142d050e000875b1e82007c011898f0fce42348908328826b0004034833100920214096808d026a050a0a7c72f11fa2cec2d78aa5153a02ac54541438b5e2a9454e8a8b0bbe056a09ac03d00d102be51283671411028e000808500d2001415080af009204d4086914302820974051414185fe1cbc47f890511fa2f444678773161a0c6a09ac00100920214034808d27360e8488585af0bbe2a72086ca0b06be296205cc001211a4854906914505a22ef2057c06900020bbc057868f0eb61cbc47f88fd17c61dcc3a3837f241a08ec1d0874d0da60432052c75b0149021600080690eb6001404280b9135600fc2b981bb12d203360a7811b09c60b9c09a83d8817301a403d80490172028a042c069000a0334024813900b616bc036ca4f06be280202dc00102720bbc3ad8567172201b402d8085228a30240d987d5012d04e6000857303761a8c09ac7d521190336000806900f60a8402480a38e5e23fc48288fd17a2233c3b98b0d0b5e16d45328aa3062e2a92034c001000a033403480a3135600fc09c8048814327ec1af8a4880d30334024813500d2028409cc72f11fa2cec2d48229159101a639788ff120a23f45e888cf0ee62c342d48ac714d616d40344135800203341988049054209042d48ac9158e29ac4af8aaf0c3e1cbc29185df19b6241447e910b086e20cc18488cf074e0e943c340dd9ed6239a066c005019a03742b080fd94460d7452a40dd8002033447d8005054203f402485af0036456406e40fd8e5e23fc48288fd119e1dcc07e811794aa0d7c50340fd97c616fc66a811706be29644a180fd14ad045e66a8be30b7e282c49b8a0901fb3fb419c40cd800a028c02480cd001a386c2d783a101bb0f2455040cd8b52029e5118367140d028e00088fb05421cbc47f890511fa2f444678773161a012410985b50b5201a618b8ac880bb4aec8f6404d800215a404b850d0832028a004c001011a06ec55581470192223a002c00514ea002402e8ae1019a029c08b8a5f1b16012410283930e62307c7d98043026a21642c387d10f5a1d34369867d17be0c0454d890511fa241c5fd8c87160230b48008e0712b2083c21390df145a25a41088a89000603ec567854512e6193c0398a11009a03f47a68e330e2e1be41fb8f7500d2037208bc0a7000a033400480491512045c55c85df0e6e23f43b98b3b0b15045e0009331022e42ec1c983a10e9a2f7c369897b159d045e000834d0696386c07d820f10c2499443d40a7800a017457080cd14ea25cc0048ad70e6223fc47e88290ee62c047d9811714be362c180898315fa40047038d47183e1b4c2c3808b0c9a1f243f287fb014e1a2c2d087b5039a0df2053c301014e073413c828700d24a6a08bc0051512001453a805d15c2033454d873111fa1dcc7d980490ab6010c33e8ad712e6002407c8ab90bbe397405a80ad155503e60a18275060903ae000823117b24ebc865805902c203e2066c00514ea002439888fd0ee62c0402480cd14be362c57e90011cba1b4c107876515710336024800500120334555873111fa2cec0758ab91886419a075c69b1ba503360048049000a1cc447e8b3b0ee6049455c8c431cb90176004803b000a2a2400286f314ea002432780eb1556045c39b88fd0ee62c04024822700ba4d1428e917f0e6e23fc5cc888f0b4a16b44828c8717a223f4379864f019a032c06f8ab8819b4d1454d8ad70de625cc5088059019a27945168ec910e221cc3eb88f109060a4c59a411f959e1dcc56b89731572445461f80b524521e0a08bc00501d62aac00480491ba61dec6c5811f040903ae0028a75001203ac39888fd015a01243b98bdf1cba2b3c55c89a100f60b7452f40ad80020e846c58d3f06960d3411b80fb015a247c064886081d700040048117012a042c002873111fa2c043b986f314ea002432780eb00bb017452f40eb800219e42ab89e101d64e3c02b908d0a9a20048789374822f001453a8009022e2b3c02485d30ef63f3452f4117a07607a2002c005022e00b4399412989da2e844de40058002045c3988907185a01240028129233a3b945428731000a1f0c530405f964a080402f4131800219d439c4005822e1cc4002802d809216bc016409f809223fc5cc802d16a2027a097c00314c6285c09891c6800b04bc00289b10001037639d80dc825f000400281290012) (q (ReplayFast.packedGroup 6 0x1240558034807300040018331048204b408980cb233a0da49198d430e5e20943ba88ff120a23f45f188cf0072011e56e8e5f239e4c0201cc7732452022404582891a562b62005c00b026200e403c8047001b0024006872e80f300e400280790096158408b4079801201e401c8241025a006c3978dcb120a23f46438773010a2b3c6c58aab15364d145708e4519aa307c7d985f308d50216004801b008101e6000803900160024002803f0096242c020c09f0e5d00e60058d3f17b20e8439788fd0ee61d34369803905d2012201cd0bb06910036093804880170024002800d0016045c39788fd0ee616048b9402f811e0052012d29f0001005682f835f25b5002e000800d001213dc12083310072005459e80b1211a00bc26c80250e5e002c0544025883e009405d402f80020054100800d0072002427b802f080e1cbc0638c1911fa0e842af877317c900be004802e8073000400a8b3d0d1a11ba00ac009238201242e985a90d3d00360008009001a00544e0872f013e009e56e8d8b0c0d0056006800925aa470482f83a3035100360008009022604b41208331001a00544e0872f04d202a472785b91e350056000800d06620024089812d23821584134400d8012386c1d0801b0e5e23f43b9874d0017027c72f4009800a002c004800d004e01048da81bd1512035c01c8014808300148da8215037900e600081b70d8e00e2013c009001600342768273004e00148da81bd0dca000433d90fd19ea038c020912f0651010633d804102661c62020c6a70a25009e0008005151206f491792de801700040058009000a009c4d5803f0082023400a80548083009c0048071000900ee07e805511fa46fc3b9835d24c1009e000800b00120034002867b05de00ec3ad80790096009c02c86950e421c8c47980b9012a06cc24787d4804f02dc090802706fe1b4c3a38041009101e6000875b05de19ec089808d27361a8c846850f1af623cc0d0860080770034002800b0012011c01d8117010616e4036407786be293201dc0090016003401d80770b1e0004177867b02761b1c07681b5219e052c799934080ef020c00640479b1644548854041821e011a01dc001001a002c004803f00f2153c372867b0082040400082ef0cf612c4846803b13362e0423c825f0e3a0cbc7d086c680830004177867b0962423402090f505660bac2838e97003201dc0d68bcb010a110c68f84250e261232042c48909161c4c259407990fa0002005c0010012001400589ab007e25a403c875b037615cc0664079800a0024005807181fa158402aca2d06ba297a005c0050012002c025800d01062814036404b94be0d7c508400b801a04e400582268077000411593b080130014004800d00764324025932b01ae2a2400a80010cf21624091404b8002003400280090076432499584ed00e219bc02a8f7700f225a409486cf0096190c07681510a82163a03cc0010cde3ddc02a8a892656421447788010a9a0b8c11c91a10232065c1bf832505e20e840a5837502b211ea038c00100760014004800d21922a24995910501e2243448f912f004608dc47784230c5d00ee004800d000a00ec99580679c360b347328d2f023a2fbc033403b80f234fc5ec80eb1cca445a004c001001a00ec3ad868f00520214004866f01fe01c436787190c021bac08488f2801302140068005007600a4864800900421dec00ac0a3009100260008085001a00ec01490c90d1e1d6c2ab841b0376012437580a315562ae42ef80091112355473f842701f6199464b866d05ca03b407186c70936128400a400980022aac2ab9345005201242a4841b0dd6027486489690d1e2e640048539019218041f68c97123d0296397910b11fa02d43c140a3801a193c379814d0e5d0216000800d007600a486480e71366014e363813e80530004029807b010a267c04d86eb08a217b44b08c97018a00a201dc00d0076028c00680a5219200140538a7515560084397855711fa047c54d40a79d8a028e000800d1366028c45389b88147003486480a5000a028c01091150aae02b488540a3a192028c00090c91366106c69480f11fd6247c14c823709b643cc1a740a5801a00140428087004200340428005010e028e2b080a6810f386c6948ff5023a0e8488585cd2159021633d901105de2732035c0a70ac200865168367142100360008005001a00848da806b04e602146298a6115062a04525861f06021c1a042c001233a06f2035c005010a01ac0de408595124414034c005003606f2010c00d000a0084034932b00d7035c4184069801a2a24037800d1506012439788ff120a23f45e888cf0ee62c34530831b150100860068a89001a008496f804d800a4cac0438006807b01ac0a34017800a4cac00b82cd1c36008c7328d2f023a3d7475f4021801a0084544400f801e336a010c00d00de001a006c00100060014034897315ba29d40068a1106ce0d7c5168a5f05422b5c30f803d153600840228aab009a2ae48e780490156177c44490910b622f442d6830712ed013600082ef0eb60f5c347928d00fe1d6c374871f1a421b1a022c00105de1d6c1eb868f012e1ba42984021844e0004034803d153600140068a1106be297c1b38a2d15ba2b3c39788ff11fa0a8456b861f112608cc0108049066a0f2201ec069000a00345088367145a) (ReplayFast.packedGroup 6 0x17e40048003001a0014096801d0eae015401f800f00720d743978a4f1286296c52888ff11fa27245f1877301120a22007c0010012000c00e803f060a25a40078013037615cc4e5807302a20a2c08d801f00020064973863905960c941e7401f860a11445908664803b003c002841b097e004c065864f025a0024006801d12e629d456b8aab15c203dc55c88ff11fa2e643b98b3b1f66022402485df014a036200ec0130196002400681370e5d003e00080130bf200340018009000a4b546a1800f2466032c324805520be39641ae8034801f350c3ba872f11fa2cec3b98905119e23fc5e8851b008e003a009c00900060034002801300820082009c00d0012372c0018005025a004c39788fd00761dcc59d8331003a193c20d84bf003e2b3c5558ae1222a047c55c8cd51f6610ea00fc00d0012010200ed1c12466350c2eb85b90d3d004e001800500e2002400680130e5e23f43b98905119e000c1828e1b0742442c3a685cd0da6007485d8664803b002470d83a10e9a45e4448926c80270004207803e801b000400180091366004c4dc841f001a1b2c067400d800a000c006806a8027000c002800d1356008400480af0026193c0358031271e007c39788ff120a23f45e88be317f6012401986af028a30742da85b30f8604bc4fd401380424b441b383c2801b000400180f1001625a4008800d0656080c46990ec8023036c000400d80020024001800500160c14078801b001a01544f38add0002237c48f400ba45e0002001c009000a090400585f90022004c011802f009601b401387510262450c39780030d5e23fc48288fd08b230742e185c117a233a43b9838713263ecc3c884830dfe2e3443986db09f5000e001875100da012c8a1872f0d5e23fc60e85c30b822f44153840300ee0072017c0010046004c008800b0bf20904004812d022604c4017805d0e5e29d452f8d8b15ae2aac5708a9b229e2ae448288fd221648a464387730bbe17a457e8fe10eaa193444d878b009e171a017c0010012044c0088013004604c4017897314ea297c6c58aab268a2b84180872f221623fc47e88290ee63f8460f80490a3a010c2d6917f0b9e166c232837d050e34f202ec009000a1cbc47f8bd117c6044401cc0030e5e23fc5cc809911fa1dcc4828c8710522f8c5e880391ef23ecc3e1805d0b82170c2688483104a0da41d1898302ee23a45468ab1031a100c35782a71a790176001872f0f8623f43b98fb311fe2f8c7bc8bd115162a8c3578c1d0712100448d8b8c80732a5c5698aa7080617047b585c3056100be0008113004600440058573005e19d402f402f80020024089802304821cbc47f8bd117c60444017814513d100be0118009265d00967b585b50b66120a011c0010026004400585f900120014297933101ae012c8a180270ea21abc39788ff183a2f441c483871e421f0c3b8849f012d0056000874706fe007c929802300c1004e000801100124cc469f83a106f21cbc47e8773002603e4572401380020054008800900260de4998872f11fe2f4447e8275058634fc1d88bd9209e02cc5cc809904822f8c08880fb13d2026459d8a9715a62a9c88e8ab51ed6170441985c306d625f200ac0010006004c0088267097e34fc1d0823126620cc4005824100120014096811301960da440e88250f1a013c012801514e90096004872f11fe2f8c5e88111002b1cbc47e8773120a321c3a686d30cda109c00a8fb30b9e02245468ab11d522a7200aca9715a63aa455340138022099c005817f01dd00461208009000a004c0178025002a0434036872f11fe241447e8be319d21dcc8b980270b8634ac3a886990daa00442e089430e9a120c3c883710e05009e0508004804b00240134015825a002c009802f002a00942fc82410072002439788ff1732026447e8b3b0ee624144678be300ba01e456c8ab3154a29644338fb31a6e303c2e7407980121cbc48288cf11fa1dcc59d805d190e34ac03c89991c8604545284079952e47a488e8ab50dbe3f940e2405d801229bc5388a671492298c36a8cdf0e9900e60058015000215cc10081bb01221b2432584b7082a18543dd807f04fe095a00ac001005e004c00585f90482002400292d520be00546a181131cb2009c02e80358e5e23fc5e88b0d0b8600d4001872f11fe2f4456c8ad10b82100c35782a7183900d6001872f0b5e23f43b98afd13060e8c47f85c316022f44695926d11d2187c8fb8191127225da017c0130016002400280d7005d004e000824100120cc401a801300722b7453a8ae11572045494f8a9a807300e403ac009005a1cba009c001007200d459e839715de08040058013251a3e0c60c807f244213541df83bd0c3100e601a800b0012039201ac00b00124b5401a8d430e5e23fc48288fd17a21dcc59d8b0d007248cc28d805d001f2b7456b861f001d01763978905119e23fc47e80478b862f44586877317c648a4044828915b2037456940399a861cbc47e8773120a233c47f8bd106620904946805d013612fc45e803915ba2b5c54d8e5f0d3e4b043038d2b13b6064c2404039940a350a01ac001000a002400592d5007226cc04b807504920ddc02c934308ae159c3978905119e011c0008009012e002c00289b300ea09241bb92d5007201649a184570e5e23fc5e88b0d0ace48cc72c88fd1676))) (q (q (ReplayFast.packedGroup 5 0xf2c484854a806b000c3684021800612e4013808100a2006c2a580bd0ae20f2c0018027004215f41ad83b304321bcc1d18d2d1962205c40a86df0dc22fec49186c319aa339c04584df10060d52013c0030382000c016804901aa000c25c803300920ecc1a0861f00460f2c01a84b50a46177c01b857d004e152c05e83a306b62c62013c00307660d040118057096a1d6c30f8027000e050c26f82ad1a061b4c07a40378006012401a84b50bbe148c019802307660d0430f8045033100d6001803300460f2c25c875b07660d0430f807b0ace152c05e8017074600d42be82190cc2205c5fd88cf19661b4c363806509be0ab412c82d50e3500d603d805a8067000c471402f800615aa016c00309cd001600280c28003270c00040278d1e0002011c08d000100861508000803f2434000401d97e2000200ccfeb0001005e5c880008027231c000400f86520002006c63f000100268468000800f26cc000400581e60002001c0050012000c003932b236a2a240068a8514f2003c009806714f6146c397877511fe23f45f187731676075a009c00314c1003e001800d14f200245428a891506003c53d872f19861dd447f88fd0bd2179c5f1877305122982007c0050006001c00b91b4801b00040028003000e46d499580f11fd62434151839d02f60034031909b12d200f2006c001000a000c003932b236a03c45448009123e003c18280d70019003e00080050006001c8da932b121a3fac151839d02f603c454480090b22160c662854308fa11fc30e800d91be0132003c0010006001c007800d15de2cf4897817d1f06004c01b880c8027000494f800c801f00040028003000e06f4006820115de4a7c59e91eb04f603cc02c8093136a0e72006c0050006001c0de800922ce08c469f8bd906f2399488b819d01d6413c22990b8800f000c54492df0002000c003800d233a09ca006c00300d2001e0018009000e4ebc13682311a7e2f6473291170cda44cc86a80031061001e0008003000e00341008aef23d6032432583f314f222c45cf400d8012000c8b3400780020cc40968003003627048ce922f000e09a2001c72f000a000c007800d00420024016400f80060024002800f0eae1cbc024801300aa034c3e1835d1275004e52d835d1451003e007800d001200140098a751556006400e807d157203dc02488fd0bbe2cec8858c451cf5007620d84bf0c9e2b84555812d159e03dc04388ff11fa241c55c911517321dcc59d88b5132a172404480d880330024009800f001a00640658ab911661a7a00ccadd0d3e181c1d080d08027003403a400f801a000c002800f00ea0082007c0010026) (ReplayFast.packedGroup 4 0xf2c2b8835b0ace05fc16e8001118214ec1f983c10c7633640ef9016800f000c0e08009000600b4017804909720d0435780130afa001c2a580bd0746007431e8571001612d42ef8e5d1baa4a4c2da85b312421884311838708ca20a43ec87f31e4d002e007800b0ab1001e001800f024a001c00e85710292006400f82a30255004e001800f002604c40e04013800600b402480d5001e001400184b9009200842a583a30382004c00e857101ae038401183ca8027000c00786810092004c25a81071215004e001802d0026007472e857112422f8c00a4021801e0de45ec8d3f0462067485c8b21004239941db80eb226643548284021801e00141bc80f901dd004e004802d001e000c35686af00260d02007c003001e070200ec5a90059005e003801c801f0014001802d009200cc2cf80e501a9002600280030a69001601680030856000c0e08021002e19bc00288a70012003a011ceb30969005e00181c1000600d42be84b900460f2c014854b002e12d40b58048802f00a40198567002e008408586c7027900a601a8033004200a40038052806b000c01a81c08047000c0e08003005a008c30140358106008601680030092008406a40278006060a010c0030382000c01380490766008425a8523006a000c3618ce709be01bc2be80d701ce)) (q (ReplayFast.packedGroup 3 0x1401980490972152c01380030002004c2be80d7079605ac02884b4800b000c0e080130066001c4b48005005a000c2154005801e001400080130022005c018938f001a00ac0674007800600b4007800105a610aa000c003005a10ac00181c1001200b400180490026001c4b484df09720d04357857d000212d42ef852309de18f4005854b1306375c49186210c4631545298dbe8017000c016802f06821b4425a84b900220f2c0058e5d0ff224840818be3004a19f2005c003005a00bc25c834107421e0c1a6802501f60c4a000c009000600b4002800f0092004c003830509720d04357857d01f2221c2a5801b003a) (ReplayFast.packedGroup 0 0x181c10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470577 : (runProg 6 (evenMask 217) (s2470577,get4 s2470577 0) p2470577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h46 h52 h58 h59 h63 h64 h92 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470577 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z886,Z4021,Z886,Z886⟩,Z1705,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z293 7),Z3712,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z4095 u32 32),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1844,Z2683⟩,⟨⟨Z480,Z3860,Z480,Z480⟩,(R u57 Z1229 57),Z2038,(R Z2882 u52 52)⟩,⟨⟨Z686,Z3945,Z686,Z686⟩,Z1486,Z2263,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R Z4039 u109 109),Z919,Z919⟩,Z1741,(R u57 Z2496 57)⟩,⟨⟨Z315,Z3749,Z315,Z315⟩,⟨(R u70 Z1099 70),Z4115,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u46 (R u6 Z1914 6) 46),(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨Z513,Z3882,Z513,Z513⟩,(R Z1294 u58 58),(R u57 Z2074 57),Z2910⟩,⟨⟨(R u71 Z732 71),(R Z3961 u109 109),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2289,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3621,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4057,Z951,Z951⟩,Z1774,Z2583⟩,⟨⟨(R u1 Z385 1),Z3775,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),(R Z4136 u109 109),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1965 7),(R Z2778 u53 53)⟩,⟨⟨(R Z553 u44 44),Z3908,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1345 u59 59),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z789,Z3981,Z789,Z789⟩,Z1621,(R u46 Z2346 46),Z3439⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3656,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,(R (R Z4077 u32 32) u93 93),Z981,Z981⟩,(R (R Z1820 u44 44) u52 52),Z2627⟩,⟨⟨Z448,Z3825,Z448,Z448⟩,⟨(R Z1189 u32 32),(R Z4163 u126 126),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u71 Z2002 71),(R u63 Z2824 63)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3924,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1389,(R (R Z2220 u105 105) u123 123),(R (R Z3313 u126 126) u127 127)⟩,⟨⟨Z847,Z3999,Z847,Z847⟩,(R u1 Z1650 1),Z2395,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z895,Z4025,Z895,Z895⟩,Z1716,Z2469⟩,⟨⟨(R u7 Z297 7),Z3718,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),(R (R Z4100 u32 32) u126 126),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1849,Z2687⟩,⟨⟨Z493,Z3864,Z493,Z493⟩,(R u57 Z1235 57),Z2045,Z2888⟩,⟨⟨(R u7 Z697 7),Z3949,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2267,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3591,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4044,Z926,Z926⟩,Z1747,(R Z2511 u53 53)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,(R u6 Z1921 6),(R u117 Z2742 117)⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨⟨(R Z760 u32 32),Z3965,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u63 Z1552 63),(R u46 Z2332 46),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R Z4063 u93 93),Z956,Z956⟩,Z1780,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z421,Z3784,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4141,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1974 7),(R u117 Z2785 117)⟩,⟨⟨Z575,(R Z3912 u93 93),Z575,Z575⟩,Z1365,Z2183,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z800 1),Z3986,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1628,(R u46 Z2354 46),Z3446⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z998 u92 92),(R (R Z4081 u93 93) u109 109),(R Z998 u92 92),(R Z998 u92 92)⟩,(R (R Z1824 u44 44) u52 52),(R Z2643 u113 113)⟩,⟨⟨Z454,Z3829,Z454,Z454⟩,Z1200,Z2011,(R u117 Z2836 117)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3928,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1396 u32 32),Z2251,Z3319⟩,⟨⟨Z858,Z4007,Z858,Z858⟩,Z1661,(R u63 Z2401 63),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,(R Z4030 u126 126),Z900,Z900⟩,Z1722,Z2479⟩,⟨⟨(R u71 Z303 71),Z3724,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4105,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1875 u5 5) u53 53),Z2691⟩,⟨⟨Z500,Z3874,Z500,Z500⟩,Z1274,Z2054,Z2898⟩,⟨⟨(R u7 Z704 7),(R Z3953 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1505 u32 32),Z2271,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3599,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,(R Z4049 u93 93),Z933,Z933⟩,Z1752,Z2560⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4125,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1935 70),Z2765⟩,⟨⟨Z530,Z3899,Z530,Z530⟩,Z1322,(R u46 Z2122 46),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z772,Z3971,Z772,Z772⟩,Z1566,(R u46 Z2336 46),Z3424⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,⟨Z972,Z4067,Z972,Z972⟩,Z1789,Z2606⟩,⟨⟨Z431,Z3791,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4147,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1979,(R Z2805 u126 126)⟩,⟨⟨(R Z579 u92 92),Z3916,(R Z579 u92 92),(R Z579 u92 92)⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z808 1),(R Z3990 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1635 u92 92),Z2384,Z3472⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1003 u92 92),(R Z4086 u93 93),(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1828,Z2675⟩,⟨⟨Z463,Z3835,Z463,Z463⟩,Z1210,Z2019,(R u117 Z2845 117)⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,Z2255,Z3323⟩,⟨⟨Z868,(R Z4011 u126 126),Z868,Z868⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2429 u109 109) u127 127),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z4035 u32 32),Z907,Z907⟩,Z1730,(R Z2485 u110 110)⟩,⟨⟨(R u71 Z311 71),Z3742,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4110,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1884 117),Z2696⟩,⟨⟨Z506,Z3878,Z506,Z506⟩,Z1286,Z2063,Z2906⟩,⟨⟨(R u71 Z721 71),Z3957,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1529 u93 93) u126 126),Z2275,Z3380⟩⟩,⟨⟨⟨Z88,Z3610,Z88,Z88⟩,⟨Z942,Z4053,Z942,Z942⟩,Z1768,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3765,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),(R Z4130 u126 126),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨Z548,Z3904,Z548,Z548⟩,Z1334,(R (R Z2141 u44 44) u58 58),Z3095⟩,⟨⟨Z781,(R Z3975 u126 126),Z781,Z781⟩,(R (R Z1586 u93 93) u127 127),(R u46 Z2341 46),Z3433⟩⟩,⟨⟨⟨Z189,Z3651,Z189,Z189⟩,⟨(R Z976 u52 52),Z4071,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1799,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z442,Z3816,Z442,Z442⟩,⟨Z1170,Z4154,Z1170,Z1170⟩,(R u71 Z1994 71),Z2813⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,Z1379,Z2205,Z3309⟩,⟨⟨(R u65 Z824 65),Z3995,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1639 u92 92),(R u63 Z2390 63),Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3703,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4091 u32 32),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1832,Z2679⟩,⟨⟨Z472,Z3841,Z472,Z472⟩,(R u57 Z1220 57),Z2028,Z2869⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),Z2259,Z3328⟩,⟨⟨Z876,Z4017,Z876,Z876⟩,Z1696,Z2435,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z4022,Z889,Z889⟩,Z1707,Z2466⟩,⟨⟨(R u7 Z294 7),Z3713,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,(R Z4096 u32 32),Z1057,Z1057⟩,Z1846,Z2684⟩,⟨⟨Z481,Z3861,Z481,Z481⟩,(R u57 Z1231 57),Z2039,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3946,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2264,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z4040,Z921,Z921⟩,Z1742,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3750,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),(R u117 Z2729 117)⟩,⟨⟨Z516,Z3883,Z516,Z516⟩,(R Z1295 u58 58),(R u57 Z2076 57),Z2911⟩,⟨⟨Z735,(R Z3962 u109 109),Z735,Z735⟩,(R u63 Z1547 63),(R Z2302 u61 61),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3627,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4059,Z952,Z952⟩,Z1775,Z2586⟩,⟨⟨(R u1 Z386 1),Z3776,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),(R Z4137 u109 109),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1967 7),(R u117 Z2780 117)⟩,⟨⟨Z554,Z3909,Z554,Z554⟩,(R Z1346 u59 59),(R (R Z2169 u110 110) u122 122),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z792,Z3983,Z792,Z792⟩,Z1622,(R u46 Z2348 46),Z3441⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3658,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,(R Z4078 u93 93),Z984,Z984⟩,(R Z1821 u44 44),Z2630⟩,⟨⟨Z450,Z3826,Z450,Z450⟩,⟨Z1194,(R Z4165 u126 126),Z1194,Z1194⟩,(R u71 Z2003 71),(R Z2829 u53 53)⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,Z1390,(R Z2221 u123 123),(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z849,Z4000,Z849,Z849⟩,(R u1 Z1653 1),(R u63 Z2396 63),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z4026,Z896,Z896⟩,Z1718,Z2470⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1850,Z2688⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,Z1269,Z2048,Z2891⟩,⟨⟨(R u7 Z700 7),Z3950,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2268,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3593,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4045,Z928,Z928⟩,Z1748,Z2541⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3757,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,(R Z4121 u126 126),Z1110,Z1110⟩,(R u46 (R u6 Z1923 6) 46),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z526,Z3895,Z526,Z526⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z763 u32 32),Z3966,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u63 Z1553 63),(R u46 Z2333 46),Z3415⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z957,(R Z4064 u32 32),Z957,Z957⟩,Z1783,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z424,Z3786,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4143,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1976 7),(R u117 Z2786 117)⟩,⟨⟨(R Z576 u92 92),(R Z3913 u32 32),(R Z576 u92 92),(R Z576 u92 92)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2185,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z3987 u93 93),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1629,(R u46 Z2355 46),Z3469⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3665,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z999 u92 92),(R Z4082 u93 93),(R Z999 u92 92),(R Z999 u92 92)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z457,Z3830,Z457,Z457⟩,Z1202,Z2014,Z2838⟩,⟨⟨(R u6 Z644 6),Z3931,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1398 u32 32),Z2252,Z3320⟩,⟨⟨Z860,Z4008,Z860,Z860⟩,(R u65 Z1670 65),Z2404,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z4032,Z902,Z902⟩,Z1724,(R Z2482 u110 110)⟩,⟨⟨(R u71 Z308 71),Z3733,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4106,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1876 u5 5) u53 53),Z2692⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,Z1277,Z2059,Z2899⟩,⟨⟨(R u7 Z706 7),(R Z3954 u32 32),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1507 u32 32),Z2272,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,(R Z4050 u32 32),Z935,Z935⟩,Z1754,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z368,Z3761,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4126,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1938 70),Z2766⟩,⟨⟨Z532,Z3900,Z532,Z532⟩,Z1328,(R u46 Z2124 46),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z775,Z3972,Z775,Z775⟩,(R (R Z1582 u93 93) u127 127),(R u46 Z2337 46),Z3425⟩⟩,⟨⟨⟨Z164,Z3644,Z164,Z164⟩,⟨(R Z973 u52 52),(R Z4068 u109 109),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1794,Z2610⟩,⟨⟨Z433,Z3792,Z433,Z433⟩,⟨Z1158,Z4149,Z1158,Z1158⟩,(R u71 Z1988 71),Z2806⟩,⟨⟨Z580,Z3917,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2194 u44 44) u59 59),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z811 1),Z3991,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1636 u92 92),(R u63 Z2385 63),Z3477⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3690,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,(R Z4087 u93 93),Z1004,Z1004⟩,Z1829,Z2676⟩,⟨⟨Z466,Z3837,Z466,Z466⟩,Z1212,Z2022,Z2859⟩,⟨⟨(R u46 (R u6 Z651 6) 46),(R Z3935 u126 126),(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1440,Z2256,Z3324⟩,⟨⟨Z870,(R Z4012 u126 126),Z870,Z870⟩,Z1693,(R (R Z2431 u109 109) u127 127),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4036,Z911,Z911⟩,Z1731,Z2486⟩,⟨⟨(R u71 Z312 71),Z3743,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),(R Z4111 u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u117 Z1890 117),Z2697⟩,⟨⟨Z507,Z3879,Z507,Z507⟩,(R Z1291 u58 58),(R u57 Z2067 57),Z2907⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1530 u93 93) u126 126),(R u46 Z2280 46),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R Z4054 u109 109),Z945,Z945⟩,Z1769,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3767,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),(R Z4132 u109 109),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),Z2771⟩,⟨⟨(R Z550 u44 44),Z3905,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1336,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z784,(R Z3976 u126 126),Z784,Z784⟩,Z1615,(R u46 Z2342 46),Z3434⟩⟩,⟨⟨⟨Z190,Z3652,Z190,Z190⟩,⟨(R Z977 u52 52),Z4073,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1800,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z443,Z3817,Z443,Z443⟩,⟨Z1176,Z4155,Z1176,Z1176⟩,(R u71 Z1997 71),(R u63 Z2814 63)⟩,⟨⟨(R Z601 u5 5),(R Z3921 u109 109),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1383,Z2214,Z3310⟩,⟨⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,(R u63 Z2392 63),Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3707,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u117 Z1034 117),(R Z4092 u32 32),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1836,Z2680⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,(R u57 Z1223 57),Z2033,Z2875⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),Z2260,Z3331⟩,⟨⟨Z880,(R Z4018 u93 93),Z880,Z880⟩,Z1699,(R u46 Z2437 46),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z892,(R Z4023 u109 109),Z892,Z892⟩,Z1710,Z2467⟩,⟨⟨(R u7 Z295 7),Z3715,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),(R Z4098 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1847,Z2685⟩,⟨⟨Z484,Z3862,Z484,Z484⟩,(R u57 Z1232 57),Z2042,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3947,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2265,Z3341⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3586,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4041,Z924,Z924⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3752,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4117,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨Z519,Z3884,Z519,Z519⟩,Z1312,(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨⟨Z739,Z3963,Z739,Z739⟩,(R u63 Z1549 63),(R u46 Z2330 46),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z4060,Z953,Z953⟩,Z1777,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3778,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),(R (R Z4138 u109 109) u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1968 7),(R u117 Z2782 117)⟩,⟨⟨Z557,Z3910,Z557,Z557⟩,(R Z1347 u59 59),Z2170,(R u46 Z3178 46)⟩,⟨⟨(R u1 Z795 1),Z3984,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1623,(R u46 Z2351 46),Z3443⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3660,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z987,(R Z4079 u93 93),Z987,Z987⟩,(R Z1822 u52 52),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z451,Z3827,Z451,Z451⟩,Z1196,(R u71 Z2004 71),(R u117 Z2833 117)⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨⟨Z854,Z4001,Z854,Z854⟩,(R u1 Z1655 1),(R u63 Z2398 63),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z4028,Z897,Z897⟩,Z1720,Z2471⟩,⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z4103,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1851,Z2689⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,Z1271,Z2049,Z2895⟩,⟨⟨(R u7 Z701 7),(R Z3951 u93 93),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2269,Z3357⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3596,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,(R Z4046 u126 126),Z929,Z929⟩,Z1749,Z2548⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4123 u109 109),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1924 6),Z2753⟩,⟨⟨Z527,Z3896,Z527,Z527⟩,(R (R Z1320 u89 89) u122 122),Z2086,Z3052⟩,⟨⟨Z768,Z3967,Z768,Z768⟩,(R Z1555 u32 32),(R u46 Z2334 46),Z3417⟩⟩,⟨⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z962,Z4065,Z962,Z962⟩,Z1784,(R Z2593 u122 122)⟩,⟨⟨Z425,Z3787,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4144,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1977 7),Z2791⟩,⟨⟨(R Z577 u92 92),(R Z3914 u32 32),(R Z577 u92 92),(R Z577 u92 92)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2188,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z3988 u93 93),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1633,Z2382,Z3470⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3670,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1001 u92 92),(R Z4083 u93 93),(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1826,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z459,Z3831,Z459,Z459⟩,Z1204,Z2016,Z2839⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1400 u32 32),Z2253,Z3321⟩,⟨⟨Z863,Z4009,Z863,Z863⟩,(R u65 Z1673 65),Z2413,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4033,Z903,Z903⟩,Z1725,(R Z2483 u110 110)⟩,⟨⟨(R u71 Z309 71),Z3735,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4107,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1879,Z2693⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,Z1280,Z2060,Z2901⟩,⟨⟨(R u71 Z717 71),Z3955,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,Z2273,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3603,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4051,Z937,Z937⟩,Z1760,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3762,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4128,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1941 70),Z2767⟩,⟨⟨Z533,Z3901,Z533,Z533⟩,Z1330,Z2126,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z777,Z3973,Z777,Z777⟩,(R (R Z1583 u93 93) u127 127),(R u46 Z2339 46),Z3427⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨(R Z974 u52 52),Z4069,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1795,Z2613⟩,⟨⟨Z437,Z3810,Z437,Z437⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,(R u71 Z1991 71),(R u63 Z2811 63)⟩,⟨⟨Z590,Z3918,Z590,Z590⟩,Z1377,(R (R Z2195 u44 44) u59 59),Z3307⟩,⟨⟨Z814,Z3993,Z814,Z814⟩,Z1637,Z2387,Z3479⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3694,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1015,(R (R Z4088 u93 93) u126 126),Z1015,Z1015⟩,Z1830,Z2677⟩,⟨⟨Z468,Z3839,Z468,Z468⟩,Z1213,Z2023,Z2862⟩,⟨⟨(R u46 (R u6 Z653 6) 46),(R Z3936 u126 126),(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1442,Z2257,Z3325⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,Z1694,(R (R Z2432 u109 109) u127 127),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4037,Z913,Z913⟩,Z1733,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z313 71),Z3745,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4113,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1900 u69 69) u109 109),Z2698⟩,⟨⟨Z510,Z3880,Z510,Z510⟩,(R Z1292 u58 58),(R u57 Z2070 57),Z2908⟩,⟨⟨(R u71 Z729 71),Z3959,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1531 u93 93) u126 126),(R u46 Z2283 46),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z4055,Z947,Z947⟩,Z1772,Z2579⟩,⟨⟨(R u1 Z379 1),Z3769,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),(R Z4133 u109 109),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1952 u110 110),(R Z2776 u53 53)⟩,⟨⟨(R Z551 u44 44),Z3906,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1339,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z786,Z3979,Z786,Z786⟩,Z1616,(R u46 Z2343 46),Z3436⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3653,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4074,Z978,Z978⟩,Z1806,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z446,Z3823,Z446,Z446⟩,⟨(R Z1184 u32 32),(R Z4156 u126 126),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u71 Z1999 71),(R u63 Z2815 63)⟩,⟨⟨(R Z602 u5 5),(R Z3922 u109 109),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,(R (R Z2217 u105 105) u123 123),(R (R Z3311 u126 126) u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3997 u109 109),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1644 1),Z2393,Z3495⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3708,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1037 117),(R (R Z4093 u32 32) u109 109),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1838,Z2681⟩,⟨⟨Z477,Z3858,Z477,Z477⟩,(R u57 Z1225 57),Z2034,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3943,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1454 u61 61),Z2261,Z3333⟩,⟨⟨Z882,(R Z4019 u32 32),Z882,Z882⟩,Z1701,(R u46 Z2439 46),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z4024,Z894,Z894⟩,Z1715,Z2468⟩,⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),(R Z4099 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1848,Z2686⟩,⟨⟨Z490,Z3863,Z490,Z490⟩,(R u57 Z1234 57),Z2043,Z2887⟩,⟨⟨(R u7 Z695 7),Z3948,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2266,Z3351⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z925,Z4042,Z925,Z925⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3754,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u46 (R u6 Z1920 6) 46),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z521,Z3885,Z521,Z521⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z746,Z3964,Z746,Z746⟩,(R u63 Z1550 63),(R u46 Z2331 46),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R Z4061 u126 126),Z954,Z954⟩,Z1778,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3780,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),Z4140,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1971 7),(R u117 Z2783 117)⟩,⟨⟨(R Z574 u92 92),(R Z3911 u93 93),(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1348 u59 59),Z2181,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3985,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1627,(R u46 Z2353 46),Z3445⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3661,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z990,(R Z4080 u93 93),Z990,Z990⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z453,Z3828,Z453,Z453⟩,Z1198,Z2005,(R u117 Z2835 117)⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,Z2250,Z3318⟩,⟨⟨Z856,Z4003,Z856,Z856⟩,(R u1 Z1656 1),(R u63 Z2399 63),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4029,Z898,Z898⟩,Z1721,Z2478⟩,⟨⟨(R u71 Z302 71),Z3722,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),(R Z4104 u109 109),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1863,Z2690⟩,⟨⟨Z498,Z3873,Z498,Z498⟩,Z1272,Z2051,Z2897⟩,⟨⟨(R u7 Z703 7),(R Z3952 u93 93),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1502 u32 32),Z2270,Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3598,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4048,Z931,Z931⟩,Z1751,Z2551⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4124,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u46 (R u6 Z1925 6) 46),Z2764⟩,⟨⟨Z529,Z3897,Z529,Z529⟩,(R (R Z1321 u92 92) u122 122),Z2117,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z771,Z3968,Z771,Z771⟩,Z1565,(R u46 Z2335 46),Z3422⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,⟨Z963,Z4066,Z963,Z963⟩,Z1786,Z2594⟩,⟨⟨Z427,Z3789,Z427,Z427⟩,⟨(R u71 Z1155 71),(R Z4145 u126 126),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1978 7),Z2792⟩,⟨⟨(R Z578 u92 92),Z3915,(R Z578 u92 92),(R Z578 u92 92)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z3989 u32 32),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1634 u92 92),Z2383,Z3471⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3684,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1002 u92 92),(R Z4084 u93 93),(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1827,Z2674⟩,⟨⟨Z460,Z3833,Z460,Z460⟩,Z1207,Z2017,(R u117 Z2844 117)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3933,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1430,Z2254,Z3322⟩,⟨⟨Z866,Z4010,Z866,Z866⟩,(R u65 Z1679 65),Z2415,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z4034 u93 93),Z905,Z905⟩,Z1727,(R Z2484 u110 110)⟩,⟨⟨(R u71 Z310 71),Z3737,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z4109,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1881 117),Z2694⟩,⟨⟨Z504,Z3877,Z504,Z504⟩,Z1283,Z2061,Z2904⟩,⟨⟨(R u71 Z720 71),Z3956,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,Z2274,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3608,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z4052,Z939,Z939⟩,Z1763,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3763,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4129,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1944 70),Z2768⟩,⟨⟨Z535,Z3903,Z535,Z535⟩,Z1333,(R u46 Z2135 46),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z778,Z3974,Z778,Z778⟩,(R (R Z1584 u93 93) u127 127),(R u46 Z2340 46),Z3432⟩⟩,⟨⟨⟨Z188,Z3647,Z188,Z188⟩,⟨(R Z975 u52 52),Z4070,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1798,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z440,Z3813,Z440,Z440⟩,⟨Z1167,(R Z4151 u126 126),Z1167,Z1167⟩,(R u71 Z1993 71),Z2812⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,Z1378,(R Z2196 u59 59),Z3308⟩,⟨⟨(R u65 Z821 65),Z3994,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1638 u92 92),(R u63 Z2388 63),Z3488⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),(R Z4090 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1831,Z2678⟩,⟨⟨Z469,Z3840,Z469,Z469⟩,Z1215,Z2025,Z2863⟩,⟨⟨(R u70 Z667 70),Z3939,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2258,Z3327⟩,⟨⟨Z875,Z4016,Z875,Z875⟩,Z1695,(R (R Z2434 u109 109) u127 127),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4038,Z916,Z916⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3746,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),(R Z4114 u109 109),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1905,Z2699⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,(R Z1293 u58 58),(R u57 Z2072 57),Z2909⟩,⟨⟨(R u71 Z730 71),Z3960,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1532 u93 93) u126 126),(R u46 Z2285 46),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z4056,Z950,Z950⟩,Z1773,Z2580⟩,⟨⟨(R u1 Z383 1),Z3773,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1139 71),(R Z4134 u109 109),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1958,(R Z2777 u53 53)⟩,⟨⟨(R Z552 u44 44),Z3907,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1344 u59 59),(R (R Z2167 u105 105) u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z787,Z3980,Z787,Z787⟩,Z1617,(R u46 Z2345 46),Z3437⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3654,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,(R Z4075 u126 126),Z980,Z980⟩,Z1812,Z2626⟩,⟨⟨Z447,Z3824,Z447,Z447⟩,⟨(R Z1187 u32 32),Z4162,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u71 Z2000 71),(R u63 Z2823 63)⟩,⟨⟨Z607,Z3923,Z607,Z607⟩,Z1385,(R (R Z2219 u105 105) u123 123),(R (R Z3312 u126 126) u127 127)⟩,⟨⟨Z845,(R Z3998 u109 109),Z845,Z845⟩,(R u1 Z1649 1),(R u63 Z2394 63),Z3498⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3710,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u117 Z1043 117),(R Z4094 u32 32),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1841,Z2682⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,(R u57 Z1226 57),Z2035,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z682 u110 110),Z3944,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1481,Z2262,Z3335⟩,⟨⟨Z884,Z4020,Z884,Z884⟩,Z1704,(R u46 Z2450 46),Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470577 ok2470577)
