import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109964048269376) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 125907840344261) (lf 495453140528185382)) (node (lf 87421443301523) (lf 3959873587) (lf 663629) (lf 17248886961)) (node (lf 10537361557) (lf 101716973658265) (lf 53332287234073) (lf 3178765)) (node (lf 29139809902627) (lf 69823216672815) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 368669) (lf 136352864600136) (lf 368669) (lf 368669)) (lf 3020251173) (lf 118211393167559) (lf 57731139051561)) (node (lf 18143619751945) (lf 34638441930775) (lf 7449731143) (lf 2039929)) (node (lf 4228112411) (lf 105016045559979) (lf 1117012018962432152) (lf 3227927)) (node (lf 1026915284316102818) (lf 140200551866527) (lf 9371954918370892693662) (lf 98967321215016))) (node (node (node (lf 5570207763) (lf 139652339056726) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 114912455614661) (lf 16712016073)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 15101206735) (lf 2105473)) (node (lf 35736342749209) (lf 4094124061) (lf 120960977551514) (lf 3309867)) (node (lf 127005875314855) (lf 106115691421873) (lf 141302345474257) (lf 105565196386356))) (node (node (node (lf 99516339658901) (lf 139653412798566) (lf 99516339658901) (lf 99516339658901)) (lf 1369121227842879528) (lf 12175328513094859710530) (lf 876645)) (node (lf 102815008776339) (lf 66524816023577) (lf 396364601467912214) (lf 141304358772929)) (node (lf 1008894837821505688) (lf 864795044787683484) (lf 53332690034775) (lf 3211601)) (node (lf 3837174995301750308872) (lf 9445602264933327044768) (lf 7181459523) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1630279) (lf 127558852591782)) (node (lf 118208171548823) (lf 3959840787) (lf 13758980293) (lf 15570960560)) (node (lf 12684894365) (lf 136902151184537) (lf 136904298930391) (lf 3293453)) (node (lf 55528357437477) (lf 106115691405487) (lf 123710025162911) (lf 100065759117336))) (node (node (node (lf 1679517) (lf 1835104) (lf 1679517) (lf 1679517)) (lf 368677) (lf 127007486173379) (lf 128108608659657)) (node (lf 3246879176145877762056) (lf 279253966913945622) (lf 14966989007) (lf 2089087)) (node (lf 10805829787) (lf 104466222637226) (lf 51133398278171) (lf 3244315)) (node (lf 56627600613411) (lf 9371810785588751548590) (lf 53332555735073) (lf 109962437656616))) (node (node (node (lf 5570256915) (lf 139652607492186) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 119311039013061) (lf 9150634525732254580904)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 15101206729) (lf 70927023808609)) (node (lf 53330676293661) (lf 4362575901) (lf 6241869901) (lf 3211577)) (node (lf 127005875364007) (lf 141300197744801) (lf 8302034753247350751392) (lf 123157382692916))) (node (node (lf 98966516727957) (lf 106114751783081) (lf 120410282221763) (lf 827437)) (node (lf 837756402579759250) (lf 101717107974313) (lf 122060287959190) (lf 17248821441)) (node (lf 1335331) (lf 1564735) (lf 53332690001951) (lf 3277149)) (node (lf 97318121824393) (lf 5570617411) (lf 6778560549) (lf 136351656640566)))) (node (node (node (node (lf 40134926082057) (lf 136352327729216) (lf 40134926082057) (lf 40134926082057)) (lf 102816082649251) (lf 56630151028807) (lf 66527500755045)) (node (lf 118209782145171) (lf 252230719546621972) (lf 14832738501) (lf 811091)) (node (lf 14832607389) (lf 9150449853405299277976) (lf 136903762043033) (lf 3244303)) (node (lf 99517145063587) (lf 106115691372703) (lf 140202699612375) (lf 1245208))) (node (node (node (lf 148439304618014) (lf 2031736) (lf 148439304618014) (lf 148439304618014)) (lf 12684992683) (lf 1035941177416278210) (lf 15638257833)) (node (lf 119307280507029) (lf 104465954168998) (lf 999913480378728646) (lf 70377267773502)) (node (lf 10671579287) (lf 104466155389082) (lf 423388398255423514) (lf 3277089)) (node (lf 56628540137507) (lf 1581121) (lf 4722803383716452892704) (lf 123156577386536))) (node (node (node (lf 84672462880915) (lf 136354475212896) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 128107132035209) (lf 7181459531)) (node (lf 50031738707987) (lf 35737953542185) (lf 5839151123) (lf 8658034753)) (node (lf 10625756967207516225564) (lf 106115557187765) (lf 12839366271999406604316) (lf 3277119)) (node (lf 1035927981531660455) (lf 141300197728433) (lf 9445746396616225063072) (lf 136351522422836))) (node (node (lf 30238650343447) (lf 11879686313) (lf 129206509461699) (lf 61030076833839)) (node (lf 4093878299) (lf 106115288719513) (lf 1777753) (lf 3195139)) (node (lf 2886000675) (lf 69823350956091) (lf 52232909938719) (lf 3342687)) (node (lf 128105521225897) (lf 13624729795) (lf 15369543845) (lf 1523770)))) (node (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 12027664488512367419458) (lf 66527500754985)) (node (lf 963870386419851410) (lf 12685058197) (lf 6376005711) (lf 2040037)) (node (lf 2214846487) (lf 279256166205636634) (lf 136903761928345) (lf 3178773)) (node (lf 125906229436579) (lf 105015911309487) (lf 140202699579599) (lf 125354526933016))) (node (node (node (lf 13825851550) (lf 125358687682646) (lf 13825851550) (lf 13825851550)) (lf 846773498580123812) (lf 3837319128084159971396) (lf 16712016101)) (node (lf 119309428007063) (lf 104465886920854) (lf 1513262256791076940) (lf 140754602934462)) (node (lf 14966579351) (lf 33539064504365) (lf 122610245001371) (lf 3309861)) (node (lf 100616656707747) (lf 4722659250934311747632) (lf 141302345490593) (lf 136350717116456))) (node (node (node (lf 1243008891927830546) (lf 136354743648356) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 855780697969082534) (lf 8560262138234951729288) (lf 1925290)) (node (lf 120407194837147) (lf 66524279119913) (lf 52232641470535) (lf 141304358969569)) (node (lf 106113677893785) (lf 103916399665309) (lf 123160135155868) (lf 3195205)) (node (lf 31338833174565) (lf 7121298999747529801888) (lf 6778806307) (lf 109963377180726))) (node (node (lf 47832447049751) (lf 3691421747) (lf 1053955576194228418) (lf 69826438291503)) (node (lf 4093878293) (lf 136901614297241) (lf 66526426882121) (lf 3293443)) (node (lf 11476967587) (lf 69823350956063) (lf 69825364418591) (lf 3342701)) (node (lf 8560118009301034123400) (lf 1459208065542299714) (lf 61029808136231) (lf 126456320278586))))) (node (node (node (node (node (lf 548883) (lf 1572928) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 112163609419970) (lf 15571148998)) (node (lf 100615582834835) (lf 3691405347) (lf 630853) (lf 15638077617)) (node (lf 12684861595) (lf 136901614280857) (lf 66526963769369) (lf 3195149)) (node (lf 55528088969251) (lf 69823216672799) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 630813) (lf 139651399532616) (lf 630813) (lf 630813)) (lf 4094009387) (lf 127007486189767) (lf 66527500509225)) (node (lf 3246879176145877778452) (lf 34638307680279) (lf 7449862223) (lf 1153058409375531192)) (node (lf 4228112407) (lf 105016045559963) (lf 1117015867454455960) (lf 3277079)) (node (lf 1026919682631049378) (lf 140200551833775) (lf 9371950412022486253726) (lf 100066832859176))) (node (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 114912455614601) (lf 16712016041)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 123709085556937) (lf 8658083961)) (node (lf 53328528793625) (lf 35738221977645) (lf 122060489179290) (lf 3178801)) (node (lf 100617059360931) (lf 106115691421857) (lf 123709890896033) (lf 109963242962996))) (node (node (node (lf 85772108734610) (lf 136355146301546) (lf 85772108734610) (lf 85772108734610)) (lf 1369129474381430828) (lf 113813212455107) (lf 876621)) (node (lf 120407194820755) (lf 66524279021593) (lf 423386749323493398) (lf 17249018081)) (node (lf 1008911880453079196) (lf 864795044787617948) (lf 69825498701915) (lf 3293521)) (node (lf 97318121824421) (lf 9445602263833815416992) (lf 7181459491) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 125357211287616) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 47833655337027) (lf 127558852591782)) (node (lf 118209782161559) (lf 1482805) (lf 14832738507) (lf 17181573296)) (node (lf 14832378013) (lf 136901614182553) (lf 123709622509721) (lf 3326221)) (node (lf 55528894308389) (lf 106115691405471) (lf 140202833862863) (lf 102264782405656))) (node (node (node (lf 1679533) (lf 1867876) (lf 1679533) (lf 1679533)) (lf 499757) (lf 127008023044291) (lf 128108608659625)) (node (lf 88520954929301) (lf 252231819058266134) (lf 13893198023) (lf 69826438225983)) (node (lf 10805829783) (lf 104466222637210) (lf 423388948615282762) (lf 3277083)) (node (lf 30239724216359) (lf 9371810785588751548574) (lf 4722803383716721393744) (lf 1376296))) (node (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 114912455598217) (lf 1925227)) (node (lf 1269787) (lf 31339772715033) (lf 1008921229322191048) (lf 70927023808577)) (node (lf 53330676293657) (lf 4094074925) (lf 6241869853) (lf 3309881)) (node (lf 819750800968704162) (lf 106115557171361) (lf 9445746397716005191840) (lf 125356405981236))) (node (node (lf 1237015) (lf 11879702697) (lf 129206375243971) (lf 1639368545190641708)) (node (lf 981871590655615122) (lf 101717107974297) (lf 118761685827734) (lf 1157564758855778496)) (node (lf 2617548835) (lf 35738356244535) (lf 69825498701903) (lf 3342685)) (node (lf 128104984289447) (lf 6644359235) (lf 468429893160960036) (lf 139650191573046)))) (node (node (node (node (lf 145138219417609) (lf 139650862661696) (lf 145138219417609) (lf 145138219417609)) (lf 129204361715875) (lf 56630687899719) (lf 57731273498697)) (node (lf 118209782210711) (lf 270245118056103956) (lf 990906280989769924) (lf 811059)) (node (lf 8117414157133615939732) (lf 1531963) (lf 136904298930377) (lf 3260687)) (node (lf 125905424130211) (lf 140200686117047) (lf 122610245099679) (lf 117657945423896))) (node (node (node (lf 1433759) (lf 2080894) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 1035945575865450695) (lf 136904835915977)) (node (lf 88520954929289) (lf 104465954168982) (lf 1712209) (lf 141304358756543)) (node (lf 12819095707) (lf 1548349) (lf 122610379350219) (lf 3293473)) (node (lf 56628540203047) (lf 35738356228129) (lf 4722803382616941264928) (lf 125355600674856))) (node (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 8560262142083443769540) (lf 7181459499)) (node (lf 10404224882845128286226) (lf 35737953542169) (lf 6107586627) (lf 8657838145)) (node (lf 106113677910169) (lf 106115557187757) (lf 123709890977997) (lf 3309887)) (node (lf 1035927981531652258) (lf 141300197728417) (lf 6913040483) (lf 139650057355316))) (node (node (lf 47830836387863) (lf 12953460909) (lf 129207314800843) (lf 69826438324303)) (node (lf 6241361947) (lf 136902151184567) (lf 53332287348809) (lf 3219847)) (node (lf 3422871587) (lf 35738356211759) (lf 69825364451407) (lf 3178857)) (node (lf 6789194545579406164104) (lf 111063963566275) (lf 127558718357668) (lf 117660227125306)))) (node (node (node (node (lf 11275534473) (lf 125357748158536) (lf 11275534473) (lf 11275534473)) (lf 1053937981860438178) (lf 113812943986883) (lf 57731273269289)) (node (lf 1253401) (lf 12148056213) (lf 7449747535) (lf 2039989)) (node (lf 4228128799) (lf 279256166205571098) (lf 1117015867454570696) (lf 3195157)) (node (lf 99517413531813) (lf 105015911309471) (lf 140202699579551) (lf 126454038577176))) (node (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 3837319124235667931144) (lf 15638241481)) (node (lf 88520954912905) (lf 1515577) (lf 114912858317001) (lf 140754602934462)) (node (lf 14966841503) (lf 33539064504349) (lf 122060556427466) (lf 3309863)) (node (lf 127004935774371) (lf 4722659250934311747616) (lf 123709890961617) (lf 139649252048936))) (node (node (node (lf 1243022086335799314) (lf 139653278580836) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 1450033) (lf 8560262142083443769480) (lf 15772237994)) (node (lf 102814874558611) (lf 66524279119897) (lf 47834326425623) (lf 141304358969537)) (node (lf 123708011454621) (lf 106115557138605) (lf 121510666272924) (lf 3227975)) (node (lf 3837174995301750325284) (lf 9445602264933595545776) (lf 7181492323) (lf 1490998))) (node (node (lf 10256632915856673923090) (lf 3959857203) (lf 1053962173398212802) (lf 13503516619794991923246)) (node (lf 6241361941) (lf 106115288703145) (lf 48934106505241) (lf 3350935)) (node (lf 11476983971) (lf 69823216705591) (lf 105784551419033653416149022) (lf 3285391)) (node (lf 8560118009301034107016) (lf 1459221259950268482) (lf 495453140528414790) (lf 128655343566906))))) (node (node (node (node (node (lf 141841429446674) (lf 117660629778496) (lf 141841429446674) (lf 141841429446674)) (lf 10994736881380318609451) (lf 125358017388738) (lf 15571148966)) (node (lf 118207768879251) (lf 3691405331) (lf 761933) (lf 17181769936)) (node (lf 14832345243) (lf 106115288604825) (lf 66526426767385) (lf 3244301)) (node (lf 55528894275619) (lf 96111964126363120197550110) (lf 123710025162959) (lf 3219847))) (node (node (node (lf 147339658756124) (lf 1753174) (lf 147339658756124) (lf 147339658756124)) (lf 368683) (lf 127008023060679) (lf 13282128667113555558440)) (node (lf 3246879172297385738248) (lf 34638307581975) (lf 14027448523) (lf 761917)) (node (lf 6375596055) (lf 103916399583387) (lf 1794139) (lf 3162395)) (node (lf 1026919682631073957) (lf 140200551833759) (lf 1843297) (lf 102265856147496))) (node (node (node (lf 3422740499) (lf 125358956118106) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 128107668906183) (lf 15638012073)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 14027432137) (lf 8658083937)) (node (lf 53330676293663) (lf 4362575925) (lf 1810525) (lf 3309873)) (node (lf 127005338427555) (lf 106115691389105) (lf 123709622460577) (lf 1474612))) (node (node (node (lf 98966248267922) (lf 139653681234026) (lf 98966248267922) (lf 98966248267922)) (lf 106114751783085) (lf 120410416455883) (lf 876589)) (node (lf 120409073901723) (lf 94298575369917379513745432) (lf 122609976533143) (lf 17249018049)) (node (lf 1008911880453079192) (lf 851282596235411612) (lf 53332690001999) (lf 3342673)) (node (lf 101716168335525) (lf 4765294659) (lf 1876069) (lf 126456051843126)))) (node (node (node (node (lf 13020446866) (lf 126456722931776) (lf 13020446866) (lf 13020446866)) (lf 129204227498147) (lf 56629748359235) (lf 15503769766)) (node (lf 100615985488019) (lf 270246767524986916) (lf 14027432133) (lf 140753059315888)) (node (lf 12684861589) (lf 9150449853405433594024) (lf 136903762043081) (lf 3162383)) (node (lf 10773132750418941878306) (lf 140200686117051) (lf 140202833862815) (lf 105563317338136))) (node (node (node (lf 13691617436) (lf 1884262) (lf 13691617436) (lf 13691617436)) (lf 11879686315) (lf 127008023109831) (lf 16712016103)) (node (lf 84122774184073) (lf 279253966913847318) (lf 14966972619) (lf 70377267904606)) (node (lf 12819112095) (lf 855787295844155546) (lf 423388948615282714) (lf 3178785)) (node (lf 56628003282983) (lf 9371810785588483047582) (lf 4722803383716721393696) (lf 117659019165736))) (node (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 128107668906181) (lf 7449960547)) (node (lf 50031738724379) (lf 66524279136297) (lf 6107619411) (lf 70927023611969)) (node (lf 10625612834976808796184) (lf 4094074909) (lf 6510321741) (lf 3277117)) (node (lf 1035923583082487970) (lf 141300197728441) (lf 9445746397716005126304) (lf 126455917625396))) (node (node (lf 30238247673875) (lf 12953460911) (lf 129207314784459) (lf 69826438324327)) (node (lf 981886983952621714) (lf 136901614297269) (lf 999917878962077846) (lf 3162371)) (node (lf 2885984291) (lf 35738356244527) (lf 69825498701855) (lf 3277151)) (node (lf 101716705222821) (lf 13356277955) (lf 15638241477) (lf 105565599039546)))) (node (node (node (node (lf 145140366901257) (lf 1638472) (lf 145140366901257) (lf 145140366901257)) (lf 129205167055019) (lf 56630687883331) (lf 57731273498665)) (node (lf 819742003801809042) (lf 270246767524872212) (lf 1695823) (lf 679987)) (node (lf 1302559) (lf 33539064487963) (lf 123709622395033) (lf 3293455)) (node (lf 99517413499043) (lf 140200686117039) (lf 140202699612367) (lf 119856968712216))) (node (node (node (lf 1695903) (lf 119861129461846) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 1035945575865442498) (lf 136904835915945)) (node (lf 101715631349911) (lf 101167352037526) (lf 53331750395977) (lf 17181958366)) (node (lf 14966579355) (lf 35738222026805) (lf 122610379350171) (lf 3195173)) (node (lf 10846928735012546469922) (lf 35738356162593) (lf 141302345490641) (lf 126455112319016))) (node (node (node (lf 29138736029715) (lf 126459138850916) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 7969930299079227113608) (lf 61030076801067)) (node (lf 10404368998033204142098) (lf 66524816023605) (lf 6107586579) (lf 70926620958785)) (node (lf 123705863954585) (lf 106115557187741) (lf 123709890977949) (lf 3350935)) (node (lf 1384489) (lf 141300197695665) (lf 7181475939) (lf 102266795671606))) (node (node (lf 47832447000599) (lf 12953460905) (lf 129207314768067) (lf 69826438324271)) (node (lf 4093911069) (lf 101717107875993) (lf 66526963769431) (lf 3227907)) (node (lf 3615787041520735256611) (lf 69823350956087) (lf 69825364451359) (lf 3195245)) (node (lf 8560118009301034123428) (lf 1613893) (lf 1892455) (lf 123157785346106)))) (node (node (node (node (lf 13423018121) (lf 126457259802696) (lf 13423018121) (lf 13423018121)) (lf 1053944579064430763) (lf 118210990497987) (lf 66527500738633)) (node (lf 13745439023113) (lf 846777897163456660) (lf 7449731147) (lf 1876149)) (node (lf 6375612447) (lf 270248416591036442) (lf 1008925627905540248) (lf 3227925)) (node (lf 125905692598437) (lf 140200551866551) (lf 8265145767599913156766) (lf 136349643374616))) (node (node (node (lf 1543675923) (lf 128657222615126) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 3837319128084159971336) (lf 15638241449)) (node (lf 119307817394325) (lf 35737953558581) (lf 123709085573321) (lf 140754602934462)) (node (lf 8191210140627843104918) (lf 4094124085) (lf 999920078253801626) (lf 3162411)) (node (lf 100617059377319) (lf 4722659250934043246624) (lf 141302345474265) (lf 100067638165556))) (node (node (node (lf 99516071190675) (lf 128658296356966) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 8560262142083443753096) (lf 15772237994)) (node (lf 120407060603027) (lf 35737953443865) (lf 423386749323591750) (lf 17249067233)) (node (lf 123708011454617) (lf 106115557138589) (lf 123160135041180) (lf 3195211)) (node (lf 3837174991453258285064) (lf 9445602264933595545760) (lf 6913024067) (lf 117659958689846))) (node (node (lf 10256777031044749778962) (lf 3557187619) (lf 1679437) (lf 13503584176538449985582)) (node (lf 6241624093) (lf 106115288703129) (lf 66526426882073) (lf 3178761)) (node (lf 93469629776035) (lf 69823216705583) (lf 123710025195735) (lf 3309935)) (node (lf 1400875) (lf 112713432342723) (lf 495453140528414758) (lf 136351925076026))))) (node (node (node (node (node (lf 1335443) (lf 119859653066816) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 125358017413317) (lf 127558852591782)) (node (lf 100615985504407) (lf 3959840803) (lf 14027432139) (lf 17181769904)) (node (lf 10805813397) (lf 136902151184553) (lf 123709622509769) (lf 3260685)) (node (lf 29140078370853) (lf 106115691405495) (lf 140202833862871) (lf 92369177608216))) (node (node (node (lf 1417373) (lf 1785946) (lf 1417373) (lf 1417373)) (lf 401453) (lf 118211393151171) (lf 15638257893)) (node (lf 3246879176145877778440) (lf 279253966913945638) (lf 14027448519) (lf 8590688316)) (node (lf 6375858207) (lf 105015911211163) (lf 52233044189211) (lf 3195163)) (node (lf 1368103) (lf 7084410014100092207262) (lf 53332690051105) (lf 105564391079976))) (node (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 128106595147913) (lf 136904835670185)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 15101206733) (lf 8658083905)) (node (lf 35736342732825) (lf 4362575917) (lf 6510321755) (lf 3178809)) (node (lf 127005875298467) (lf 106115691323553) (lf 9445746397716005191888) (lf 117659824472116))) (node (node (node (lf 98966516703378) (lf 139654620758136) (lf 98966516703378) (lf 98966516703378)) (lf 11879702701) (lf 129206509478091) (lf 827469)) (node (lf 120409073868947) (lf 106115288719541) (lf 122060287959238) (lf 141303956119745)) (node (lf 1008911880453062808) (lf 864795044384964764) (lf 69825498701911) (lf 3195229)) (node (lf 101716705222823) (lf 5033746499) (lf 6778806309) (lf 128655075131446)))) (node (node (node (node (lf 1122313) (lf 128655746220096) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 47834058006599) (lf 1908841)) (node (lf 118208171532435) (lf 270246767524986900) (lf 14832771277) (lf 140753059315888)) (node (lf 14832345237) (lf 9150418326558640242840) (lf 119311441666201) (lf 3211535)) (node (lf 10773348923201055662114) (lf 106115691372719) (lf 122610245099727) (lf 109961363914776))) (node (node (node (lf 385055) (lf 1917034) (lf 385055) (lf 385055)) (lf 11611234469) (lf 963883583378350274) (lf 15638257865)) (node (lf 101715094462613) (lf 105015642742935) (lf 14966972615) (lf 70377267904574)) (node (lf 14966595743) (lf 103366643761306) (lf 423388948615217178) (lf 3211553)) (node (lf 56628540153895) (lf 9371806279240076607646) (lf 4722803383716721328160) (lf 119858042454056))) (node (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 128107668971721) (lf 7449960491)) (node (lf 50031738740763) (lf 66524279136281) (lf 5839151171) (lf 8658034785)) (node (lf 10625756950164884652056) (lf 95507501207548606221221916) (lf 6510321693) (lf 3162431)) (node (lf 1035927981128999074) (lf 106115557105825) (lf 9445746397715736690848) (lf 128654940913716))) (node (node (lf 47830433718291) (lf 106114751766697) (lf 120410416439491) (lf 61030076833871)) (node (lf 1286173) (lf 106115288719529) (lf 122060220711062) (lf 3187075)) (node (lf 6644080675) (lf 35738356244511) (lf 69825364451415) (lf 3318163)) (node (lf 128105521160357) (lf 13624713411) (lf 15638241445) (lf 109963645616186)))) (node (node (node (node (lf 145140367032329) (lf 117661166649416) (lf 145140367032329) (lf 145140367032329)) (lf 129205167022243) (lf 56630687948871) (lf 66527500755017)) (node (lf 963857191877664914) (lf 103915996881045) (lf 5436465223) (lf 6577340466)) (node (lf 2214846491) (lf 279256166205636650) (lf 136904298930329) (lf 3326223)) (node (lf 125905692565667) (lf 140200686117023) (lf 140202699612319) (lf 123155503644696))) (node (node (node (lf 1695919) (lf 123159664394326) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 1646665) (lf 128108608430249)) (node (lf 119307817394327) (lf 855785096552431766) (lf 1513254010252525640) (lf 17181958334)) (node (lf 12819095703) (lf 4362575931) (lf 121510733373595) (lf 3227941)) (node (lf 96218610196643) (lf 35738221944865) (lf 123710025113761) (lf 128654135607336))) (node (node (node (lf 29139004497941) (lf 128658162139236) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 8560226109437932765320) (lf 1925322)) (node (lf 102815008792731) (lf 31339638497305) (lf 1761367) (lf 17249067257)) (node (lf 123708011454623) (lf 103916399665325) (lf 123160135155916) (lf 3178821)) (node (lf 26940786663461) (lf 141300197630113) (lf 6778806339) (lf 105565330604086))) (node (node (lf 47832446984211) (lf 864788446912544936) (lf 981897982156300482) (lf 69826438291535)) (node (lf 6241394717) (lf 136901614297257) (lf 53332287348761) (lf 3260675)) (node (lf 11208532131) (lf 69823350956079) (lf 69825364418639) (lf 3309933)) (node (lf 8560118005452542083208) (lf 55530236715075) (lf 61029808365607) (lf 125356808634426)))) (node (node (node (node (lf 13423149193) (lf 128656283091016) (lf 13423149193) (lf 13423149193)) (lf 3288703019) (lf 127007083520195) (lf 66527500738601)) (node (lf 18143619768329) (lf 1499191) (lf 6375989319) (lf 16644866228)) (node (lf 2080595991) (lf 279255615845777434) (lf 1117015867454570648) (lf 3277077)) (node (lf 810742502202319010) (lf 140200551866543) (lf 9371954918371161129118) (lf 139648178307096))) (node (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 3837319128084159954952) (lf 128108474212521)) (node (lf 6789122479188201341064) (lf 31339772813353) (lf 14027448521) (lf 17114579134)) (node (lf 1318945) (lf 4094124077) (lf 122060556427418) (lf 3260715)) (node (lf 127005338443943) (lf 4722659249834531618848) (lf 123709890961569) (lf 102266661453876))) (node (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 1663051) (lf 15772237994)) (node (lf 120409073885339) (lf 66524816023593) (lf 423386749323591702) (lf 17249067201)) (node (lf 864779649745649816) (lf 864795044787683500) (lf 1826911) (lf 3178833)) (node (lf 3837174995301750325256) (lf 9445602264933595480224) (lf 6913024035) (lf 119858981978166))) (node (node (lf 10256777044239291965458) (lf 3557187603) (lf 5436448837) (lf 17248886993)) (node (lf 10805813403) (lf 136902151184565) (lf 66526963769417) (lf 3211529)) (node (lf 1351717) (lf 69823216705567) (lf 123710025195727) (lf 3342703)) (node (lf 58827831894059) (lf 125907571876035) (lf 468430992672604198) (lf 139650460008506))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f43c88019126107ae4ef82ef11fa07ac41882b103721b944ee86990c8609d435183db016e1a6c084835302c2068c289801d03f5277e17788fd0256277617781eb10621b9446749db8d3220aa4ecc2750d0d12f632184bc89ef13c427b84fb1052205437384e18c8e1a8a25ec6e50d4507ae17782b1037206f447e86a109c213c44ec882510d613e427e88150f22020c00c89b102ba00340648039083612f422d81eb07b20d441aa806693b313c4045809301221e4401c800d0a06109c414858509cd275621384e689c3138441282ef0562070441689d5102a185c17782b1034e070441688fd012606f401c89cb106606e4048800d13b617f42ed89d893b70bbc15881b911fa024400681bd012600e40e0882d0cda276641784710cad275627089d51049275e23883f293ab0bbc15881bd11fa024c01c89d384ea19144e6c4bf0d11272e2cc86be89c3138441982ef056206f447e806b139604e435f49cb80721afc2af859509be220e266882689c30bbc15881c1105a138430b88831029138617782b1038220b40d388fd00d6220c40a84130bfe1a44270488385de23f415881bd03721b0c44181c1105a19b4417827513961f1426b86a100d619144e68791117620a428f82db0ace138c20489d1027e029c2d8800f0966116a4e8c3d906aa0d4c01689cf898a1a224e6c64505de23f415881bd037209d44e58083003226c400681fb0072106c32c84bf08ae083c1ff81a293970d4444483290262083c4e3c039138e195a441c2ef0562070441681b9037a23f4441860f0c2e09d440a86ad0ace22ec41449c989921a3a441c2b1034e1ab42af856f104e17f430085d30bb6104c415882f102a220c01c80e5011a0cc44548542910711cc2a180e7001a0ffc44149c788ce11c4016800d06aa036c19549c585760b0c3e2835107b1270e129865893830a041bd8318937f0dc43eb43ab838e0ae21d4c3ab00660ea24dec41309c526ee2a786a701ea16b24dcc383136f15e435849b5885e129c34449b38c2217fa4d8c391010e0aca4d7c6d3129d26b6140836b054d26ae1cf86b69353094434349a784a21a2a4d2c27b04f21f524d1c13709dd26862e985d510b9267e3c1870c933b1b0435a499b84f60a324ccc4750cad265e2ed866d114d265613c82c30551264e18283d8932302544c7c04f0655263636486ac931706ec302498986e21aba4c3c711006126162f1869692df0024073896e930713344ba498182f6086a4b0c5d312c125fe2ed85fa92fb09e414649778a0625da4bdc18b051925e604580c692ef052c2d6497580ea137a4b9c5450b99246636689188287050c2d84971838e18324b7c4790a8525b623c854092d719b42fd49698ace1ab24b3c4130bfd259633685fc92c7133c3764961835e17fa378c7850de1257e0a48895912a00c24aec0750555246e336891a92b7015c1474959829616c24abc2d504f60cd414649558c6e180a4a9c701004925462af85cc929f0d14353494d86661a9a377c33d0d4d1bb637786ec9297104c26e4949868a1b443534947806219ec38a876f0ef90d861f7848908090d7e1b0802706bd2516263868e92870bbc4a0c1c103f124fe0e28604927b0bbc158493b885a180a49cc491080524de2158602926b124420249339266207431087b49267184c30a87a88d7b0e5435e4931860a0574063492f8a2a173a496c4230c0524ae2c285c6925318bc302492787261ada492c1bf0c09248e0db81f69243161421084ec923f071c15a491d86f623da48dc3750d5d24662b38914922f0d1445b491586ea1ac2489c031070a1c4c3bd87509223104c2fd48ed893223b2460c2fb1181243e17d827507b11dc63b886fb80621bec38b490d867a0c62485c3ed086124262af84ee920f039c19849058cee1ab2481c345077524062e9869691ff174c2ff48fd870e0aca47dc1c10c0923e61ce832a91ef159c35848f58b321ad2479c6790d5d23c612b803891df1b242b585b111db126c35648eb8a0e13a2474c57d09d1239e14082a68e4b1e0c39248e582760eb2471c6b109461aba470c5990071237e2c386b88e4f1e1439348dd89ba128435648db8ade1ac246cc5db0bf9235e19b86a691ab1b7435b48d38b1e11cc2a148d18b221afa467c27507c123360e082b491970e3444448c98d92158c35848c785ce0aca462c4250c05230e2c984ee918309d41f148bf872e1af245ec27503f122ee26486e90d1d22e62c884ee916f151c3534411882217ea45ac4250c1122ce2ed86968e7f1cac3bd873e916309ec19e828c915f1b0c35748ad8dae1ad2455c0df01ce0394455800d041608440168465007122ae06f80e508d211bc0168207007122a623a82170019229e0d785fc914b0c9c2a148a381ae0caa450c3a10b361afa44fc05305212276082832a9137039c29f489980ea0aa244bc1af054d225638786f3804a1bcc38146ed8dda0012449c4750cb9224600280250dda1e0c380488f8df61d92446c4731117165429d488986a20caa443c37b0d5d221621284e69107106c440c46f07e521fe193853e90fb06c40d9887b800a00c437887850e1d21e6387803090ef0fbc32b4875811613aa439c2d50fad21c63eb82df0f45205e438883709fe205a438c4f509f22062437c86d0fae0b543de486d85860b243e0486b906221a641284f51051) (q (ReplayFast.packedGroup 6 0x1b7c374883310520fec15d830505f61e443e2843989fe27dc13c89e103aa10e435786ad070215ac018870f0f0a1c0c39a89fb0b521a9c1a580250902120c2d9843f013e0284155829102d6063a21cc27909fe278404e84390ad6126c25085ab087a1a94050828e887309e44f589f700621c3c38a87850ede1c0c3be89fb0b5220ac353863d06961a2401284b30906198c2d584390cf61aac2fc82a687f707ac3ed85c510621b0436f88330dd220a400b881509fe278413a83fb0d5e1ab41c0856b00621c3c3c28703138e1f1413c82c313ee16a4353834b004a0ccc24083d9027e16ca2d4c54d0d4a0094114828c87f707ac3ed85c510621b0436f88330dd220a400b881509fe278413a83b1138e1f1413c82c313d627dc04e813f07b20ccc353828f051a15342d48229004a1c0438387830ef61c343988031029a1284050843c813b13fc4fb8279058627ac4f081d511de00c4387870d0f0a1e0c38187590dfa27ec415863d0d1212cc2d885b30d56153435283e505520a3c04e801287cb10f421f83e507f527ee3338669004927de2a789f3869a1a9a4f5c24b04920a9a4f0c383139315b435849c784ea0d44487869d10561984417832913da083c10b821502a6271a02bc057069a0a3a4c8c3811129263e4f585f2931b03ec14749098e1200e238bc08f02791c26070832a8de300943b787088c7f15bc26684dc81c30384006460b8a8e209a2e2c6e509ef190c4ec44198b8a1a3a152c69d0f8904ae09783e0802f04ac182801704ea19144fd89c905490fa62e9882a87ab1bc400242a593ee0f7a00bc1eb0fb604ac17d87c504f20c1c41883050f220aec3608419105618fc305812b060e20c4182879103d61f6c17d87c507aa0f3415d86c1083220ac31f882509ee09e421b81d50e2e20b436f88330dd220a428186ad0d5e15b42b583810062242438682a50f061bf400b80a500aa21f42ee85fb07d21a5a484c2ab11471804035840912121ab23adc06b081213b238bc63f084a18240d381bf131913de36f883309ee1c46336882f0cb2083c3448215098a12fc01688a30071106609582bb060e20c40f587db05f61f143608279060a1e4432284190c1713f403a82ab0552182c36f88330dd227ca305c1a700ea1b7c41986ab09c610242fc860a8833191409582bb03d61f6c17d87c50d820f341ea8279086e209436f86e9106620a438b86af0d5a0e041c1855f0ad600c438887810eb61064416842509de01ac4c844198ba617ec34b83e908311c5e27b86770cf219b441786670cd21a2426284bf065208541078039005a0454077889489ef231441643d7842a0ca2095c27503d61f6c27b869d0f8a27843c882c107ae18fc09583db07c20ccc09f8717131e1a64418498f89fa263a4f7c33306512786095801903d61f6c27b869d0f8a09e431f869910620b0c13a83db13de07ea323c7850eb113de13a81eb0fb60f5c500879100ea04ac1ed83e106660d4409f87c504f20b0427b883109fa0a34155898f02fe278227bc1eb0fb61e441ed83510f8a0b041f0813f066601d432384f70e2e003c0534a0184ea006409581eb0fb60f6c19983510f8a09e4500883105860a340bf864503f528063238a0093d3102427149e5809a040403349dd803202fa095c2750255223e0bd83288e2f09e44f581fa8c17182c416412b83d61f6c1eb864502560ccc1a883d30f8a09e43728831138a0a344f2817f034e07ec155801900ea1e42095c12b0d8207ac3ed83d709ae10dc1ec813f0dca20c44ee86df10661ba441489690ace23bc4dc88f7049616c42d680310a9a1c5c44784b6931f003c00c879100ea0b3c053412b82560f441eb84d703d6263c4f48098825707ac1eb84d70c8a04aa500c01903f607e434d8a0089ef13dc34d8791003207ec0fc8a0182ee068c11b822f065104ae4e8812b07a6263c04c49f392d220a24c6c2ab00d613ac277850713e620a44c6883287af20941eb882d13fb10944aa49918c12069c155489f8cc220ba1ebc82503d61f6c44f89910c7e1a7434c87c5106209e416183d713fa09d41ed49ff8362177c2fe43d784ea18fc34e87c503d61f6c13c869910620b0c1eb86e913da27f6199835506a60a34016817f080217ca1ebc50f00320314063805307ae0a440bf81fa9323264413a864507b627ee1aa8353005a131434749f793be0caa4c8c9910c8a09d44fb49f98cda1ab24fbc6e913da27d61e989d093e7228447086be93e3085c194498d8abe26324f6c32b13be0f624c8c89f104a00644f6850f0032031c0f585f507ae0f4c32281f903f605dc0e982530651227e0f587db104a01ac4c8863f0d3a1f1413c86991062227c16182ab034e09d41ed81f513df0ccc4f5c17f0519227e31f81eb0fb61a743e2827900d6227c3c882c10556069c4f289ea913f1a743e2863f0a1e006434c8831058609e415581a703f207dc1eb817f113e03224f5c98f012a27a6098832a93cb0ccc1e889e8932326444f282750c8a27ac1ed812b06aa27240b049ed84ea19141ed81fb03f20d441a98177034526460f589e5132227ae322827513a127a6146817f03e9264609583d31321279e2af84e693cb20ac2e988250a1e006404282750c8a07ec0fc817f02ee003420e845907ea17aa4f1c6df0d6d27860d381f293bf04a407f816093bb20c441284f110d6) (ReplayFast.packedGroup 6 0x294619a8a4f828a0eea526c011087d29060c585d30cf22902525c18b133529262128a06948f0b6419cc27b0671291604580c29487135437a4a418bd621e424186f2947f022c2744a3d8bc228ee2698696947306b40d4887a946f0bc451ac08b05650ce619c8a33830e0a32328c6510a5528c62798814945f0dec1544a2d89961a3a515c4a7099528a61bf837d11291bde02c86f70e3d289e03582b281a303444484a2585ae266a510c6b11065261e51080d28e431c844c34a23829a1be43984a218e4e21e250fca1f05be0b543d04a1f8f4e0b643e04a1d943a0b3416c87bc943b1e8416187a28edf0cd43b74835943a20d4421856f106d20d62b185671069287642988410ac2212250dc8510a8e211a50cc599142f166c01c4a15895212bc22d4a1386d6113619b83b8889311242268688942301d42714a0f941e1e8c1718788941f0b3c1668786941b0fbc2a04a0b842e1962504c4ad0cad281e3178602940312bc21a49658bb625924dfc9bf140128161b8837b0fad26fe35889fb137d280e432866110b528063f689150fa927ee1bd86b093eb1fe43f2828106f60c5a4b0c85b0f7621844b087ea8f1f00cc2d045018a021e3c27f85050f2d1e3e40c85030f1d1406428879d0a0220824f6c1390131211642585030f311e16425854710891e0e04882b28f0308b432c477b8d2e17fc26dc4db05551d8e0bc87628eeb062c458476f84f60b444bd476788ea0fca3b1c22f033d0b16140836b058a225a3aac6c512d100963aa802480631dbc01840058ede00123aec76f0ec51cce3b787328e0f1dec38346f98ef61be237bc77b0ded1bd63c086f48e6f1e0439b47218f021c8238ec7810e391d3e3c287748e7b1e143b3471b8f0a1d7238ac7850e351c4e3c1874e8e171e0c39e40318e2a00c2383c7130061009638580248e0b1c1401246f98e0e0092002c6f900091bde37b80048deb1bd400249bd89f226f24bbc6d512ed26ce2e989b293a31b2c48d49b185e226c235ec6df0d7927160c8819b0435263e088855d12ff00ac1b345a98032031a1e6c4730a75005e00b8389071600e42d483cd04ea18c434684a70c0522ae216860c89ef17342e3815d0a410f361e685a9002e0e3441984f70ee71b0c4184717882618fa1e6c5a9079a20a400b8389071600e426082750d150f3600b838d10660da4357882d002e0e344198389071600e4336882f06d223dc35883cd10491c3e254868c8b53005c1c688330dd220a42d4863107161b041c4803906d224ec381c8f7104918962398656879b158c1e645a9802e20b4360838d10660e241c5803906d21ba441486af11ee1ac433688250ac620bc1e6c82708e6234c193865e833b006422d4017833a1b041e6801688971b0c41943fb803203221e6c60f13b1067613a819d0c4a005a0cec27507f6005c30786e51062067440a8617105a1b7c374883310521ab44b4855f0ac62094413893b0c0a180c1e681bf037610ac1e98039001a039438b43cd8d5a25a42b18825104e24ec30281bf00720f2e072832a833b005c307819d079a27d20cec19d002e183c30281bf079507ae2b78826833b1b7c41981eb0fb61b9441883fb0dd220a40ce82bb05f61f1413c89f70d5e1ab44f083810ad6158c01888270e1e1e1438185a90d4e0d2c0128663105e0ca432b88ab0655067600b882d0c2220ac3078689098a0f64344844b033a00b40ac89ec889707ec22585f287f709d41fd471183c61812386c0ff07b90fee00b83fb0c4b183c34343fb802e183c0f587db04ea1b9441883fb06660d441aa83cd07a60d4c3e289c5005a09e44e888150c3a20ac344848d131d0fee36f883303d61f6c374882904ea005c30783fb086e189415d82fb0f8a09e44f089eb08721c34417443993ee19cc018870f0f0a1c0c21c470d8cae1a24380c4a5090e132a312c0170dca20c41fd861d10561ba441484ff0c2e1b7c41981eb0fb609d41ec869d027e1f1413c82c313ee278447789eb00621c3c38a87850ede1c0c3be867b08731994331802487f7205437488290dbe20cc00b81eb0fb60fec417866d0cea19cc0ea89e100621c343c187730cc218921fdc0170c1e0fec4168329042a0f2a1fdc6df106609d400b860f0e210f2e3028603111e108c20f890883df04d419540178b8a20c438086c3002d02762668824802f027413a85c51062005c40a897f060a1e4417d87c503d61f6c15d870107f61ab42af8439105207bc199835507960d4c353802d0a8a131c2e641ef83d61f6c00b88150b8a20c4380897f05760c143c882fb0f8a09d421c882907f60f7c0ad815703dd028e02a80a283df1a2c34384c7098207bc0168039040e08e204ec2750b8a20c400b881512fe0c143c882fb0f8a07ac3ed82bb0e020fec04e835506a600b421c868b098e20a204ec27512fe0bec3e2870107f617144188017102a07ac3ed83df027e0274414815b140220b433689fb105d2806318868693f71a2c19484c7041e00b24e3c20f065125fe1fd897f105209d41ed835506a600b44cfc4c70d1525fe2e288310e020fec0f587db002e205427f827507b60f84199835106aa0d4c09f87c5005a09e4161809d051a11f411489e113ee1abc47789908eb3267c01847358d9e20c2380c83307f61ada2fcc82f105a126e209897e87f707ac3ed85c51062005c40a86c104ea))) (q (ReplayFast.packedGroup 6 0xbc404588fc95cb0e7435f4ae384ae0732493c2f102ba0f620b9c6df124d05ae0b9816b0519125e24b84b8893316cc24c84b6946714e432d4343868628ca570c21506612b7e24f85fa95bb08541cf833095b70d1436383b88aef1b7435a440f8aee103c26e4ad98d62238c3b84ad786121464538c6e514e12b560e5860495a715143534ad18ce61d62092c383055204943584071870601c41544acf8c8a22ea53ac33b14e92a6628b8a9880f301e426f474d8dbe1ad21a7c6f90e9a0d3a566c6df0d712b2e1a8832894a30dbc5284ac986fe2722563c50f09d12b160de838f056d27ae1c089eb0d5d2b0e10a865895830dd415345d98cd2175c2ec8890957f17fc0398a38957b12b42a0461b8c3617fa55dc64108b921ee20a841710f52aae1f6843484630cac11883308d271a4c1464aa78a7e2a262a18111091600b24adc6f30cf51dae09880948cf7127c09388788803015413f828e80df0cf4205806f0802256c189835f0dd220c454482d90dde0cec13d833d051e291c2d28a9b0f22142c41288150ed62aac33d4a9b8a2a1e42544c5a5154e292e264863b0d09100619e8401067220c2200c82b0802102c189806f06be1ba41bd83691496007c5444a9982ba0322544c35f0fb61e44178815d07c2032411a810d06c9292e1898a4b06bd100620088308ae715cc482440188160c4c037835f0b4a2a9c04d801b0802102a525c40b0dd2132437785450ba2057400d840080df102c0378a9892b720c416c8a9a86730b64525406f86e2200c1bd83690dd22a2413d85a505ae20c45238aab0672141c377895b11621ab4412876b030201ba55cc4cf07a92a661b8880308161a7c374837b06d2169441887db15122a6400d8401154f291c19c44018dd2132431d845d08021a3c139802d02b62aa42e84a9b949620aa544ca9b0fb524ae260892a86730b5c41888150a0a2aac35686ef06722a245534ab78ae61ab255ac4c70ba12ace13983de956309cc345406f89fa133426f84dd00de1284545422182da08841014aaf82de063a556c2d70f21193e18b864f0d5d2aae377848505b20cec51485730ed529160ae8a44955315143774aa78a92152c5144a4585e2291233dc4cd09f21bbc26e86ad01f61524209840f0cf51dc63b8857a954b0fc4255842e9547104c40a4aa18b122a7e2c28038953b062c0ee4a9b8f222a660ae82f107b92a5e2858a3e80f713e403d4a838a0e2212540c7c114f70dc43584a798bf61a4426e4a738a9e0d04353440b88161f12124c2410492077a3bfc091001919ee1be837f0df628a43bf86650cf5298e1c88a628e07143c51f41a98bbe06a42fe440b80fe20ca122c40b14f501fe381807f048a1ec437288090ede29ca53ac485144509163d5807f0e062a0412286b10ace157c53a82bf14f1091635882d704892a061b886e5100529ee26784dc94b319a44a9407f80fe20c2518c9b1007101fe414807f0f5f0b643d5407f94621ebc292807f0d62238c2b689f714b128c65408a7b14612a065408a82952b053438387309513188c0088a8887d70724306406f80de0f54267869707d61372549c1c305612a460d788e6867709ec19d498d8c52231219dc33b13192a3e24286f292b709ec19d895a951b07f432c47038e061f1219fc33f044a0c5a545c37f06fa21e2544c8ed094210f2517c281145d2a1e358837d06fe1a9c2d58a55067e120444a431b862e0c6c14480d4950b0cdc0a583ba8f5f29ec3d747038e0620a2293c3190a4e1ac2381c7031507209c53dc5470ddd1c0e3818832823f047c02180d48acb049c2b2887894db174c30a85ea8e071c0c414433984f61bbc242833900ae288e2a886f90ed11dae24285510ed60ce4012470394461c0c3d54a59867a1bbc2a6827b13360c5c357822914b1299601f80588e0729b453c82bf05a20b5c3ed88030f2229943814a798d6209164fb856b0ada1bbc2a683390de6091443c4a6d8a4a28c641882d904f60cf437789f706321ac42a6856d14f5288e51187aa80f7138c26e804700f501fe1bd87a306e20df41bf836904f60cf451885030dde27dc4cd828f0a9a08a402a807f0df2254c37886ad0e561c2c3bb843901aa19ac18e8185040528c63d3878705e228c427a8a6c94630cf437789f71336153411480a29447288c54082d705760dc41bd87db10061e44532882514f213c45388a3081471bcc051887894f3159c1b8837d06fe1bbc4fb854d15061bcc53c4a838cd2276a511ca8105b220c2051c56b14aa23b42a68a230b6101fe1be837b06fe09ec2b585670b4e1c1c43c872b0e461bcc112831d01aa01fc0514a758fb61e4453a882495031494377854d13ee0df41bf827b067a266c19c8a7b03021bcc378831d10f21d042b5820308721ab253fc99b067206044484a7d89a2010c26f4a7b84f60ce414786f9007e1cac06a4a798e5e21e4476814d0b610916357827b067a091418b4a778e4a254a32ac655040529d62888a3e94e71a644254a718c821a8a46ec57711b929be2bb890494db28d43d64a558ad62952535c71b10f129a6336884e80ff010c03f4a6782f60862532c3090a2226c404584e90566163c531c38f00712986409836b0fd5297e216803894bb032c29f4a5b848209240ed4a59848a225252bc2a913d61c8403e4a5591da16aa39fc0d50e7e080a529c20d0cb1) (q (ReplayFast.packedGroup 6 0x2042436c86d10e503a602680e886c700a40158362986708440be4c31873e30be1d08038985b1ba434548218d62280a074c10101d113ce40b8821107e13cc4284c23983a308c4334967908221844b3882298571f2436287d2985309ec4864c27905e176c4164bb197621ec2612c82f12ca20b2611c6cf10a5307e60f8a029843215c3368854983f1ac460ec6c30d8a214260dc277166d305660a8838983321342b3883a9343268442b85db10a9305e41f856710a130562b3884a982709e444b4c11891a100a607c02d181b11b432b4b9d86b22e72605c131009e02621b2c02900560d925c9c6e9172530263088b308bfb06b433885fc956b1ba455a4c07871e0f82602c2750c6207e2601c68b0d0a0934116863d04ed3006199835b0d4e2c3658688110d8e219a5ffc3fd08ae2ff624383f2970706445c1492f899224ba5fdc19b053918ae315860481a303340684bf984ae072a5fbc08306212fd6157860c81a71c9406942b781160bc415b4bf3874a00e25f8c89f10552fbe13481f291c32f8c2cd88e0916b070445a4bed88560032470c8e117c52fae0a5885297d30e441c78a5e97cf10ac3064be5870e0caa5f1c09109dd2f8639b870497bf198442a4b718392297c277446388c612c424683f2892f235c18c854514b910fe21d8497087d0ba61748b70814b0b8c00880a497bb18140e4892c97b7129c2174bd9803e146c0624ba18b062e825ebc26b0d112b4633a8ad08d930e5c35b46818d9201fa1aec68104710d6e1ae835b00592f560d381af16a21f8a56dc53f0a76037c547c46d005917de36383750bee1aba113c3450d8e2b6c1dd894f044e2c3c07b8a8e97a72f4c3c682c90f112f4e17082cf0fad084e109803897a318343028629085d2f3e33f85ca979b0d541a9802c979718a44964bc9870e0ac25e3c6af11c6251a58dc22b16352f165e287b30c3221525e2c6110c3e1ed21a7c22b069d2f0e5c787d10d3a21625e0c32906562efe1078bbd81be00b25ddc62f0846181a4bcc2f512f1068e11b81a297730bd451a4bb785a6100246fc6dd11bd2ed62cb803897670f54379827d06852ec63f081af10991c5638a872e975f150c45c853b175b04145ba4bab809602520f7c13b03dd2ea612a82188c3706bc30d44bd860e12f25d3c4ab07e211da5d2c5550a7d2e8e005847104352e86236802d0aaa036429f48b58c6e22d25bac13116e92e7e3138604973b037c1974b9b841e19625ccc58516c52e5e33687ce96b319145ac4b958dd227625c9c15d0b9d2e4601c858b0d692e3e34d87c4811f023c0064b8d826e0142479c37d11e52e2e3808684971302040064b8785e604e409d82b2970b08b413b45b78b6e1a2a49ec1bd12792e0e0dd81f6970307243024b7f8276181430184af11e12aee11b832894e311d421746138ba6184a49ac6410992144c53885c706120c1c00d8abb08b60fb449a4b7d8f7e0a043de4b7b891611e25bcc5430a7604140744b77804e15725bac04f01d1182e305882896e70d842a1853b020a12442ae4b71837a0ac25b7c16302ca041c00c80c496db04341b34b6b84aa19625b4c3a30d6d2d9e15f897a96cb16645b1c42109cd184e20986130bf52d8621a8b5f88b2116c246840496bb1b642c3c5870d692d6e00c81fa96b300640fc4713812613a2051c6c5014515661a2871280df0a2c037407f851601fa2abc55700521562389c34d0e2501be0ea806e80ff1aa403f4a858da62a121a1c2d1068525ae2ed896a96af1b1c4a74ac585de2b12533c25314cd2cb62558b2c83b705e40ed476b809e1daa496c92d00712bf60278afc96ab0dec473495f828a257a5a9c28d052a09fc02c429180aa0a420f0c01105ba07825a8c08b05d60ad25a7c56b12092d361ba8b06969705e40d04b498dfa00540ef4b478e3e01625a2c1b905612d0e0038066847f0eec1df823f04c12d0636f8b3f871a1ada59ec00b08092cee13c82aa915f19e4457824716612ce63168602966f1bac3454b35844e08ac1df4b33890a12042d94b318ba617f2597c6cd0ac62452596c3f108612cae07b83ba9653001c0744b278d622c9609184de96470b241564b2180e615e426f4b1f8cf222ba58ec4750a752c6e11383b89633039c1974b1781ce1502555c0c9018e012c04c473b88b62aac22e41b580621cec0da44db8d2a136a571c7d50ffe265c3fd4abf856a2b8c159435986ae0d640164a43873e1afa4c3ca7909ba138c33b8691099e134455f44d389a6290a298c5310a5604840798986962b18c44924713867a0d2c1c2871312a52c4e1ca86b696231a9c2d3c5a707752c3e35788e30236090443c4b0d8d861b444094b0b89921ba42e84779804a1de43354b098bce1a4a55ecabd0a7d2c1e13c82bd054d2c1641d8a910fe5296e2b786ac92fb122423b41db845e08620c4c2c312f9060e2e981830312076a448c4c90c5e115a0edca3910f2076c11386f2831306b452d85fc830706240c188909607024c1594b0185ee190c3514aff8022293424b843a95fb04c404b4afb8c6223ea57cc1a700d60ae22bbc5810aed2bde1a48af58a961a9a579c5750d612bc64e181cc95df0f7434083d895db133457645eb8cda1aba2ebc6e915d50fde1fb85d70bd52bb62b784de95d7130434240138dfa004a574c39d0d6d04762ca86be8237046c08e86b095cf) (ReplayFast.packedGroup 6 0x102440f87cd0fca21341a689e114aa225240fc96b105d1f66307863b016a1f643f3c833105a20943f3866d105d1f9e3aa884e8fb302d431d863d0c1e1f6429d8b2d0d3a308c27784e70a46022c41987e710be218c408891b0fd11f9e3f389d10f8633023ecc0b50c7a1a7441985450dd6308c3ec83690fce20443e889af10a11f9e50f89ee8fb3263c1958329020a15742478c028f8733944b245f78a86122c1ac85bb86560cbc12a821a816b02d42acc773106502d62ac863b0c7a02d42dd84f7098e14fc06f8865005916ee05a85590c7618f430785bb0d3a32b4596853f0762169429284ef0ed620cc14f882f105a15ee2bd85ea8b77142c0ae8bce816b156431d863d0b761a7462e8369016a17dc41840b58c1e1f0c4b381a7016917de30785f7196a02d615882b9062202e405a8bce8bef287c4f78cc913a21aac41e8cd30fb2207c3f3880f0bee2442559c665112927be61f86af044e2e5a2ddc69d0ab214fc072863b195a2cb444d863d0c1e13bc273850b062202542f785bb034e0ac41938399124f05f401c88d988de00322ddcc251065156631d863d0aa615540168559161a16ec34e8b0d0b7a0e1c3b987c28ab3154c2aa802d0c7a15642dd88658d3a1ba42de838907162ac426080388b7b09cc3748bcd19c60f7c493815704620ca461c820b045e2acc15c45bb8d3a154c2aa802d0c7618f42dd84e7165a16f42f78ce08b77154c2aa802d04e61ba45e688d90b7e142c1c38c628ab3183c31e863b0a8a16ec34e882510ca27bc14f88330cc61a9c6758ccf0d5a15e43d58c27105a1f142fe855893df219435387c3186a333c67587d913a116ee34e863b0aa6155401685450b762cb4353886513de0da467588670fa6252440949ef8b7a27bc35345bd8a86039c1058207001a109c66845bb8aa61554016863d06c2139c27785bd0b76142c6768137134e0eb401c8091055e17bc65c8881001933b618885450462039c29b876b05620fcc006894d111d33ae66786ae99d3217c4b5886299a300e40728542956733440e64a05940a298246cc5550b7e16f4559802c907b1eb441d883d0fba06bc46c4ce798c21fc2672c7ab035e1f6a432c8650f9e2d5c4074ce38dd209cc5e683df07b605741874cd391b21804209881e9993334c6644ce184e62f3411c4cdf8fea235c4044cd184a6334266ec58f0b2600e266dc57f19b3160c01c4cd784da0f7a628cc5110a61b4c4094bcf979e1722652c81509fe20a2439c7fd10e632943dc495d8fb625743c84cd58f8a062c3d54cd38d5a1ac433689d099a3093c11c4ccf972e19b41a2880c90e321c416482cd0f4d3336254868a999709ac0de82589993203c48a87e6998f1b5c4d54cc58a820c9432e4cc394160032638c6df18e12ef629d853f09122ef2660c7e706ea203a65fc0e506612ae643c84d1157132f615f895c997712bc3064cb9841605f227bc6e909ed1f6624d87d893a320341ba87e48fb3207440089d10fb132de10b83309843227c61086ac838700e40e18c32996b069c6124cb3915e2252619cc33007130d63f4881106ea30d23c7c0370f1d310e0e482b08bdb310c27443618bda0d82162c7ab058a1f6a658c85110ce23dc41f484f903220dc426849b109d31563538c550fea1efc4d787ec8e1b315438687be995f021c01c4cad8afa14ea655c075145d1f0e43288610f76208c3f588410bb6186a3b6c7fb0f6e320c3f347518d060f822bdc66d0bb625ac4b286ad048e127c09387070eda1d442bd838512221ea403787c2815f0ac405782b8995303dc1df4ca78d5a20bc336882c994b01bc3e84ca38ff625943fc404f809e0032530ca610ffd259e43288610bb6259a650c7f906e2203260bcc1710cd327e6018658993b320429f4c8385020b346414c9b8fea159c3f94a7f88e615fc29d42439062209427e879084070c7418c824304051c361a287ec848b287c62a86a7062e12141b587c10f4e20041228a7e8207040c386461b8826186a64cc0dd0019325e16287e8831b2f840c64c95992a1f6a025c04b001932561b5880299270b0c16d878899231fdc44387e2991f1fe44fd87e4991b082432c4c8b81c60032644c7ed06ea1f52643cc230815321619e831c99070dec44b421384261962640c0d901c631fc0164bf785720ac45fb800c98ff294c006436186c22fc25bec9a516f931f6158800d038600e263dc37b0fb503a609a80e898f32ac40164c7784da30b263ac7ef09fe1fd2639c7f706e2202a638c26d0d1531be12a825104711f2e3f182c30f9531b6107865c98d7287435786b111c61a9c5cb834d18da17ac635856d109931b642e87b718261f9a635c6630cea2252634c5910d69319e63288110da62142632c6cf0da22022631c30f07c5318646b880298bf15540164c5d905e20cc2f5882c989f00d46274c5b88161fc262cc1370266315e028800c98ab0cf419b87c098a71fdc46b880a98a31b1c3628808989f00dc1d74c4d97362b6a1e6c3cd00710d861b08656989700e42568b16989317ac3fc827b067a193a623c4ef09ce14443b54ae38ff22b8c3d24c4589f22052621cb750a792c163ee8b050f59310620587fe987f203c2f5880c987b00dc1d34b97972e1f3261dc7eb05861f4a5efcbdf10b930e60278096986f1b144144c3590ce21ce43185eb10bd21b643687e9057a)))) (q (q (ReplayFast.packedGroup 6 0xb9c210841d14c610ea227c6690cce183c0d6882907f315ac2b688790de6153c1a486a68123029432488a30f6e0d8404841ad835a19e4598438586b22f02048c60f0121076626486e9156200b40ad844e835311b42a984928123199c4578669099216942e9855f086e14940d4809105be0b8c401879115362e4a048c8e309920244412857910f21bcc07781d710061ba4558883d112d075e1a48b2b0d4d024647185a50abe149426b85070f461dc43ad8803022a046c3ed83bb09ce0ccc19b88e9084210743f88091001a00e41cc89f08353174c35581271662229c0d485fb093e19ec3b880310c8e105443d84d90ea60fe434b8a6d051207641c2866912b60fe41a48a6d0d4e075c65448a3814a20aa44bc02d08da124a447c0250de61d9443c84b7023616c243fc6f3096e153c0a485ae90e708bc5a5475b835e17fc3ad82ac90cf1ba442ec15d125d057e09480ff02bd171e26485070b8d1ede0528bf08f471ba426485070afa2ac441e85c68f4319dc520476d883a00323b5c7910a0a205237dca6305651806263802c8ab30b7c170878689371fc44c48802888b2974614443d86e2089a21dc78318f90df6041800c855713bc22284e8814b20cc34e80a4836b037429f40a5814a20c205ac6fb0eca10ea052c0b5014a189431d863d0c1e1b0c29282ab0fe2321c2d2843d036a1ed424d87cc836b0a7c29285590f521e843d6833d0dde09ec53781b50cb207f42bd831d0d562a2c07989bd0e4e047a0dac4130d5e2444300837d06fe177c0da45598cb207f42ac857b0f8917be0bd8af08af70cf413d83168ab301bc3e2443d8cb207f421e87cd067a27d221ec7ab143a2df421e8897062e0cf43de443d86f610f2155c2ab0fe2321c2be865708ea2cb423fcbe309de024c109800c855711fc15587f888ff2874643857d0cae2cb427384ef0a1601ac3b58a2f0a7e2aa43de443d80de1ef2155cb7d143a135c3d287d5035e225c09282ab070201ac45186770cae1c1c23a8b2d0e4613ac46184ef042615f400685230076026c03e443b887610f423f84b8814b1a740524147828e2252052c60f016a18f431d85590a4a029443387ff18821eec3e985a509370b643778a4714e9029643985250eda0a7c05287bf0f9e1f345cb8c870b4a15ea052c76d053e14940528c870dde169424285ef09361edc336857b931215ea24dca4705b20cec51140a58fde1fe43d287fb194619b4624896b0d5a126c204849f081a157c09387f309ce28e4278827f09de22cc035808b008202943c5476d95c61db43e787cd0f7a265c3d0476d8eda17be3da85ef10b91db63b6866d1892221c03787a28bdf01bc6244539979a2f92279c41319ca17fa219c479162d0e7e31d863d016a259c2f7869d08660e7c1ce83a103a22aec01c88d90b2a21fc0be443386c2183c35f85950b2e306c2198039186626ac108888f0dbe0cc406f8366886716542c884330b2e14e427986df135600e2279c5810b22157c1b380df0662086c1298c13057201ac41284f309c62e844164c139826339441645398656039c29c83f30019306e2c88595086608c4073853907e60034105817d034e304e417882d1807176c2ff8ba19546209255dcc4b1135236646c8038951309b412c48d991b2222a4b3c63d016a151434e8a89107a2e8436086df131e2aec1b4839d0f8a21b44b38949101a1e9c60987d6974320f44d58b771742263c1c68bb50d7d2e865bb8c3115752dde2ca86b495770cac29a86be951315dc3e149ef87360e6401c45f781ce17dc44d44698a7e14ec06f846900592646073889b04622a24195491b891615723ecc0e508fb08c423e444f907a113a23ecaa70655113e2e6844f0b9502d6419847d016a18ec31e8659041e1f642c181ef0666308c56186250d4e15146628c0f08da0d542658c1a8fb318942decac3007111f605a863b0c7a1f6434e8625158600e407287d108fa246c29f854308da26446118b0d107a0e2c2de49918c4a2b0c01c80e50a8611b429f854513222a9c5d08bc106d232c24c8c20f19c2259e4a78810923703943b1865d123611b456d8763123600b4493c111065d246e11b832e8fb31a7436180b5158618943ec803901ca14fc2a1846d0a8a0394353833317820cbc1b487c50716083c3588b57104a20f42b3880890cb1964107884f95b620f62a98c5e8fcf142c5c947d98c7611f623e8625158600e40728543165a139c27780890a451dce55d819e88fb189423e8b6b007204dc32b8b2d09dd11f6561803901ca2e941188c0e816b02d441943258712335a05ac0b50abe1dcc65342b78eb21d0c13140b58c76183c05a87e70d3a20cc3ec80b50c7618f4307832510be1ee443189970fd20e1c431885f19d2259420481a709ce0adc29143258fb202d4611863b0c7a0d84307847d0a762cb419284e709de022c29143258c1e02d4611863b0c7a0d843ec847d0a7e14ec596889b09ce13bc29180b70bde02e441e8aef179a0c94234800d196a05f241ec0e507120c9c0e88926903f11bc01c447d88fa0e1c51b852309ce1024417896b10591f0e0158b7688fb151465286a7045631ac1b48333065604142ae802b08fa0da42a286a706660ca43b1832b01ca14dc073822b103e223c61984950f861f343f2884d069a27844c847c38f8620ba40fc6a70456086c11d800d07e6) (q (ReplayFast.packedGroup 6 0x91604884450b02076431d85910c7a183c36f86b3048a05ae34e816a89e7176c279416b902a20943f8882f0bf219344168c030ce219bc401882902d61f12122c5810b22205c2cb85950abe196432b821303fa17bc23a8533001a00ec01c8209104a1fc460780ef11862fdc5be82450fb5111604886bf0122111435a48578916150a3bdc82d19ca2572222c1d906d21a743e2877b0a8a11143f8477b81221b7c36e8c5484170d5c10541d9906220ac0ec889e8edf0b340d782810ef51d961b486ba8eb7002423c43358ede200a0b5c27b05aa0cd4528869702d62ae229ac6df16250ce619e8338870b1ad42ca84ca83b3076434f4361872a2a220ecc765012214d41c286df06c207c40ec864504ea1a2c3ad8029111a132a1b0c3970b2e1aea0ecc0910eca0e141b085350c9207641ad88d9114e006c5a080271332215c32c48a7804e0bf40308159114d23661c283610a6a19240ec80910dbe31e425f86df0f471b2435b839500710e1629a876501221e8c0148999070a191465288d91187003402f8c99001a14fc028855f0b2201ac41284e3154620b21c2c0910cb20e143d18999005214d41b087651186236400d8649004e215e5d4885691871e8c0488385133200a429a88c311b307c42cb8c9c9187018464c800d00a2020c41682c590060b143f8485781221afc35b88d1140219fc42b47a38a6a02443adcc0f14a6189432b8c8d08ea00343ad80390b2e14fa1c2c53501221e8c014802701be0e143a98add0742195c10b8abb114b11d400647a39736303a29ac76501221e8c3e186df0a6a196432b85330d7622945d448a78dbe230414e83dd034222961cb81f08a6b0e3435d853511111e8e40187650a8a024446b87f10f4600a4082811117822b743128c2e9147021400648578a3e11523d1c7c3181d1d962bb80908e87140c41441b7836e2fba1aec40911fd082e105819506b9024604888328dfb0c5c18e836f01a919ee107832e8b6f0934345453784aa0caa227c26d0b6d02460488830879b2f341c483de81231b0c04841f385f6066c0f9426393f2215a06ec2ef168a1e0c00640a581ee08fa048c09101ba0294610423995021efa094cb9b00590246052869f014a20ac416812901ba241404886670d6220a43f881a98cd219ea048c12901ba02440d486b106d206d43f88a7b100506d613a82fb0dd20d6c1ed41a9898e098a094c0910d56037435883690f460e1206ec0dd1061038e59882470d5d0376052882b113e029441586fd01c626642af860f025206a40da85450fe2037400681f1022a20a42b58a730a9a20b4457875914b106d6353822b047104a6071855f012206a40da812901bb14fc29d80dd151d04a630789990abe20a4006882d03e2113c29f853b100604cc094846d06b6243a0f8c625042506d604886450dfa038c0d489990abe183c2a281b50d4e08ac33387f1068220a42b5856d0cae11b45968537005a043c02881f1196630620f8c0850a46139a0dac5450d4e024432280e303520ccc2af800d0322303c0148105021e0a742a182fb03e21d920d4c3610abe06a441e802d036a157c41e8b1d06c206a4016800d0c4a2c741b081a9042632045d242398d4e199c1e6856b0ada08e4377834119661f321e6c7f50dde1f2211cc7bf0e861fe2071c55f04721f0c58e8a53001a14fc0718c8d079908e611c855f163a31fc29f8a7f01c6323401c4239814a151411c869e912f0c140ae83e290ff003404284e88473024437e819b04e200ac60082390412189401c8ce70dd2055c460475b81c6189401c474393ee32ca37ec55f0dfa1d0c56d855f0f6e1d6c10b821510fe15742368543111f039c006487f821e037c2a18473001a213e4c88b8d00711d6e427875b0ab9213e06f89268f6f11d43128ac319a11e8e0148c0e8f43043c14e476588e6132c59b475b88da19723a9cb9d00591d0e3e18b1d113631fa37ec55f014a024434f86ab109d06a626381a88d570d5c138820f033608e20a2c761028917ee23988a50cb5050e073899111a60cc42c982150071009601286f30eca050a25bc677082e17ea0a1c879096e050a2d7c2e7056102460488830828b21e425b81450b5d127e5e68bc0889f199c33488af07f10246048882c83b311b426284928123029441587ab089e076404880a50f6e192440184370c1e303441486ad0cee199c33486b10cf61fc41b48679093e1f144fb87a1111e0e0c43585030fb628dc3c8467b94e628a2323c5b10b671d7c25b44d9979a0f5a227c1d90122029432484370c1e06b441486690cce2414358837910f21d643af887e83b31edc05286490992098c048860f035a07642be844f120a1ac440186670cd21ba463c80ef14521bcc3f8887901be0e0c29c87da893f0d6c24f8888889f29ec0d688250fe2199c3348a6f0d620da41bc88790de603bc016820f146608c20ecc0a50f6e192426482630122113c0ec8802893f2efc194444f8c1e29ec0d684c904c61fc43338669120a1ac41b4837910f21bcc077802d14a608c410780e711260032048c0911059098e1b081a881231eac04888a3014a192413182cd05c6157c41487db0f22159c381882484c7113c33486670c1e06b42af84371052159c2b5856d104a21e43ac86f30dfa1d0c3af854f04c612dc35380f50b6613c428180150f22077c51f8ce48877) (ReplayFast.packedGroup 6 0xe24469803885ef11f417b8699171e2fc43f88775151a15ea17bcc510d3611f417b8c5a82c3022c17c816114690bde34c826308fa018c2c9858f05ee00e40de82b117e22dac01c426b84d6190e0de81f88a6f14dc197461b8d322fc22dec093007111f634d869917e2098c23e849f8b1e164c2de447d958618944278038846f150c5bd853e834b08dc0d2416191e20ad2084c3e107b604240b0426384c62092183c9c510e5098e35084e112ba1a641838bdf060e098c34c86a109c211f400b882b105e1eac4198ce50c2a259223ec30704c61a6435084e1070e0bcc15881a708fa005c415882f106624cc4b2447d870e0bcc15982b115ae2bf423e833104621e3c4c043078d32098c35084e1093e20b45c7861b0dca09d432183070256256c626461b90561eac3ed82bf04f2186c56b877a8c371f6c2e9861b1029127e13186a109c20e1c606849e84c71a6c13145bb86b200b406f85ba8bf708c410d42638d32098a122c3a104890d9e1b380e715b909160728cb70066165c122847519a10d9e10a8893198504762ca85fb023901460f7823116da0142131c96706ce18945018bdf18a2227c131436792ce1a84270897b0b421e3c0f78135027204ec4c78331046215041b38029021a0144454497b8d421384427803915862fc2131cc1504c5213e01980e50a7e150c245898f0f861574197810f109e22a645484790016086a4b3c6a109c2257666386d716ee24365da88ac9177145c55544e189c220c2320c1fb03ee093c0e944e189c22e3a2c0c6e50d0913860d18830861709b43434251860e13820d1c7f1121a09442c0857f0b06157c145830b0072276c13686e70c82068c15e815d0612145c32183e1003e0e3c55541a38bca00744ae8643060e068c25e464184da190445d49638dc61904387c4c90d090c2e40188330d8e29ea095c6e5060e09d438785a1027604aa128c82d121a09443f8828b12c61b94412830b0832102c13a86430e1e2e1c2d049638b2a165c01c8395058b1b5c35b4251921a1fc41288c510abe200c53d883284a316542cb86d70d6e258c1d382510d0e190c162496396d200e249ac8030da620a20cec51509920672486c063106119d63628a86887319d421c46818b4a1a020c1c615030506a636281a887f31b341fc44398d8a10e2080c37502010dbe36a836e83471ba40d1476f8c321dba427c0e7109d22be3678b1080df1aa403745b98c2222ba227c5b9089d06b630a81ac8bfb176c2fe48e98b222eba2f7c58d0bdd07ce13781f2913309ec642488d8a162912436c1c914bd1dd61898a048eab0a2c4364751806e2e8a1f7c3ef12f914361828b5a86df0dbc527443d807e080a031c69900c5106641486c510650cd62688962861720cc41487db0d8a2472181c23d0d7d0bfe64a87db10061e4416382ed9052200c5428790857b1b9c28b83090d45018e03184190dc620b415e82f3126a0bfc183830916fa259c4748824857b1fc415d8803057a2e3c5ae843d10650af63f8882b05da1fc415e882b0fe20c0c185833485db0bb417b833488331fc403186390dc61a8c28685170a26007434d81a310561a6c4ae41a384ea07e40fd8177034610641f1450d80c618e437186a30a2e2e3c45688030f2220cc169843c857b200c3c88c950fb6209414082c71131018e456806282030af4113406390661a6c031897b0fe2200c3e2827b06e214fc065890c80c71a6c03182bb060e1d4442587f50f921dd43d84063905225ec08080631059040631c86e50d46143429f853b111a2cb4277809316ea040c1c78039094a1a12031c6390dca1a8c4bd869b0a7e14ec41280630a32277c41987510d8a09d41f0836911ed018e3a8875504ea11b42398a2c809b0134080806292f725ec37286c10a8a339a4bdc97b0a8a1fc46288c6092f71a6c31c897b060e26263a8882892f7256c13a88290d361d424adc95b0222042c1f1495b8aba123c347492788161b144888c2b10b625ec3dd4911867a30aa3a8c7f10ea220ca487c9e5017d223629f853b165a311a3d6cc9110b518e631c882c8ea31b142054639911a22b4419888d0c7220ac44689270ea224443f88643066b1eac19a87c48ea31fc4446864111d21a6c321895b16fa1d444c487ad0fba243c3c949898c86259e3d587db19ca1f1465e87908ea31b8c3208643003e0c240ae8517018e173c55581370ea1256e4ad864312bb1eac3e28cd50f220cf4512495b85e61904321801f02ba145c06380c9179e020c2aa806689f713ec3c84927986e249a497c91d0f59236646c84e8924f223445686430d36316a488c69b1119243e1bd82cb15211d5641488251066230c3aa48ff98f61fc2474c50911d223662738b2d0c99230e417866d1065229e3678836911b02444ce816a8e7f1b3c3fa46718d9e2132337c4c706b5193629d8bad0a8517e61ca8397007108f601a8c3c823f29dc08f411787720eec11e81170e7d17be37088be8a6704b409b80c685f70bec0c8829c89e709bc1ec444588da32020b5c16b10610e7e64b885e83b30e8c35f416b83b202440b584450b2a165c2de839e888b02440ec816b073e290c1c2c7b70cb2189410b8039048b0e844c8800c82d70244222858103b218ec2c885970b2a18f43078245070a05ac4178173102a2094279882c870b30341c286590426327c5588c710431))) (q (ReplayFast.packedGroup 6 0x21ac2928829104a20bc40187f1055220b461388d70a9a153c5f881c905aa0a920e4c337039219941b688ae8553200c3f880e7004a1afc1d280390552235c2a281a311150aa63138bf0851306040128ae483032094144886b004a200c3ed82c917e21afc1b482a5100620a41458345115e0602144c0250d7e0da440187db17e22e7c0d38b0705490a1e117821a83b30704315411f810e20f2073c0e7004a22b2073c831023e039c4128b6b11a105c63f888030fb60a04143411f82e2009407388250d7a07644688369023d0a1e19b8496823f14943f8882f10061f6c19b82810592075c33186650632047c15440e7804a135c073828714861382143c4d701ce21ac012852502e2135c414882d0fe21af40ec8803192a1f6c19b82c9115e045c2ed81c883070b244574171804a290a03cc56900f1039e26b8033006e009435f8a4304ae039c5e88bf10d7e095c01b89290f6d039e004860d07e22de2012c5970b2a00e40738025058a018c2cb85950b22095c12a87d90c1a197c3198a70804b14d42c8886b050e05ac292855f0b22039c1b384e102e20e8c11d859710522094401882d0fe20cdc17f8289082e105420989bb11ae15344cc81f1001a00ec01287c505d21a743d5882b05be0dbc0c14025866e09ec16a828f116208a401242ff8c2e186440a87ab0fa22f5c3c884b312b10a262c888250746157c26e8691051105c63258117904a200c3f887db066e3254164828103ae0cfc18b831911ce05c453e81168513138c57c85fe850f20c407383670b2a16443f88659050e26641298929085d0a1e401860d07d6069c3ed8c950592239a073c53501ce018c16286d7040318b44d441c9866e26ec332866312a6080434b84dd05120a1c0e442018e4a1a54268833504021bf2073c8310b22209407f855f0b2221ac0738181905220bc6138803105a1f141a282d50cca198c4dd86f90de2254c38f874503021a5c26e827f04fa072620a86ec83031a542688335051a0a3c0c08059029608fa0b1c84d0c2e2062095c407103a187442a40ff905e19843bd40e78b2a2fc4313893f0c0a069c0e480ff0d3a0f0407387f110061f143ed8c95160d03fe5f8869d0b2a165c5f886270c0a07243ec8b15061a171407f82ff0fe1042e221868881cf0024073812b0a6d03fe00f85910a36165c2ca8aab02c603fc083802902162f642a0875b13d91dee34e882a8acb096c3bd436d8de60db42b248a98d9e212a452c4bf0d09224e1d286be846f08dc2a1486f8c5e05aa3e8c2f5003209aa012c0fb14461be40128b468eab1d5443787d0846f12ac1f882368b530c142d448658036115a222cb1d0889184e41b86131095111629d84450a7d213e1168688907b0bac159481f84e2066c0fd481b89661a22203c6110c2e206a181c591006e10b41818be3080d1ede32b8475085e270c306478f8f1e00e23a9c2710d1117ee0a989928b8b0f141278329113e132c3444433883e114a203cb79103e215c006405192ba01421e0c00d083e180a0e2c2770d1104ae44f898f086501461e084070b06018c31680510b2604ac09d80e500662e1c0e28cb715a9071603184070782039409d862d0f6e071428ec0330a39101e03183c10c5a1edc2038469927e00e2203c05100c618b437283c10f6e180c20385a108561f642fd87530019101e3db830b19b1037e248840680a30f04031862d0f6e0144005893f0072160c072813b03de32dc34d898f113e25b2028c063078218b43db869b0b8a2e6c60780df08d201444cc800c88d31f6423480388b8b018c1e085c50066039409d851c8b8b18b43db87d90b8a003401c8753878a241a2e2c62d0f6e002401c8753049e17123dbc4af0c051d4e2d08bed0c05014609c813b00a117ee2d0858194be180a28ec5fb066111a610a865f120e2292127c24f0c090f16129860487830f0403183c50c5a1b8c57543c7832a1d4a1e2c3c100c618b443283c5001624fc01c80e5046d0f161e0806310ca0f140068469078e147466883f10f6d14763168033040e1f6419443c780c618b41e08865078a003423486e3046a1a1a1e2c0e7109e226a1e0c0630c5a16044498007001624fc41e80351276181449686030376071c0bd8bdb003e0eb404c869b0dca1a341e383c507821a8c197890f0a39227e014897e9127018c316883d0346180c2a18429111d20f62c080630c5a20f242bc4ab12e1213e42b896e907b1f641c5869b109d1f6647886048b03018c316858112761f622c0c99100c618b43ec8035006e181449686030852129c00681bb0b0218b424f89b48fb3018c316883d127e1f6401c483d9322018c316800d107a1edc1f88cd10a86037c302855d049e123c344483d8a76180c1f8800c8f6f2ce4031478f885222020e2c605038a05ec65f8038834712ac301406382121a845c7878f034615f4031478f82121e3c66d8ac30c351e3e30d886502111dee0fe82588b8b1b8c343449f84ee08b411a832888d320f423442f7849a1962131c30902ba22ea0a1c11b0775042613181090dae31a2084c6990d362e3c131814300c6164c2c782f70212171462d89a5093e1ffc42987bb0fd60afc493449f934a1b143fa87e10f62212c4888b6682131b941798161007209b41c7810888fb230c41641438c360bdc131849f04c6050c50587b70019050e0a180e70716) (q (ReplayFast.packedGroup 6 0x2bac01c442f898e1a121efcbcd07160f7a20dca670c09105e2e685cb09921482203caa109dd0fee0d789b287e3108c50343c78c62072a1e0c4fd13050e8e3f982810fb90e4e1758a34858b145400c82c4870b05dc0e5436f90260094403436d803228fc0458979025e2dba1b3c6ad04961ac2182c305119d0c8e27a85ac861b1b9c351425d84ba1a5a11ec23d0d6d0c1e01b83ac8607004405a42ff899a15bc29884dd07ce1182174c2d5044d0b1e52a8a950b590b16264864508b50abe13a8ace8553157c4fd429789921152148c48d09221732042c089010a11a4006428989ca180a137c4250c66180a128c6e70a260942134c5670ac21fac01287de84bb20cc01281f8843b093c343420197b61a120fcc883104907ce5308775191107263ba88e6837f28fc15a82b30b12161447841b78c6a23ea0cdc1a308f1051e1dc83bb04ba051a0c8c41f07fe115a040c1c9010218dc0c882c5005906460408637033502de41580998c2220b2040c0990a320c1404084090d3a09d45ac81a7106220ac4d9882c8103020402e81c9060a0064322827503f214340bb80b6810307240df8191006e0204182828913ba191413a84bb036e231c1e4868e83930204182806102b227720dfc08100320c140a980bf0066191413a850d036e0a5c1c885fa836f0c1400c81c903f10646182819100ba00e414482690c8a273a0c8c64500320c140c880b7860a006440f802d0032131422b83fd0019026604083050032031405b85a900ba054c0db81f30322080404c821d03e602042d4815300320c1431b81bf00710876322873b08b2123440f802c8133191404085a900320c14062805d03e6054c0c8800d083e00e4562809884031db4276419b833609bc28641f38102006418280c500ba1914182801904ea12fc0fc850d08b605dc20d800c836f00640db8645142906de04085a902a6006418280c500ba24c40e981910eda006404085a902a624c40f94191832206dc01c41f389d6074a0f1c41d0836074e2ce80250b4102de182806102b20fea048c1f3005902063228080810700940484081810202dc00c8083006a022434e81d300162d820e9c0b7060a020c0a983fb0102021c00c809985361902041c081016e0c1400c80990522078c01c842108360874003808303a622f20f1c0b705220204182801904d214340fc8191037a0804042876c8133020405b83050032017403080ab0552012c0f184590836107401c809904d2190a154c00b03221a744918039043a10845af41e380960ff41ad802d04de0aba040c0b7060a006431b81bf010200e4211829100ba23ec4628098810318dc1828019170602dc040813702a600341fd841f00c2116c22c848d06b613cc01640b7860a006416386371706078c01a80b705520d6a0f1c019060a0b1c31b81bf0162143c01c842305d20d6c17f81e305390bfe31b81bf0072108c34e89430132002420284bf08ad0ba6163863700320ba417f41bf837e09a40fc42a98102003420f8bfe816f02c41638637060a00645c180b7053a0aa401c8081026e00341ec841f03c7078c30442ff884612ec22b42e984ea1122163c0b7060a006413a864516b214340bb82af06b61914162c4c504ea1a22157c2a903f20f6415781d2855300dc019826903f223c41ec4291860a00641fd845b08b20564246828986b62fec016420183a600dc0198200843b003404c81f7832206e40fb4201886a002404c41ed85b609fc148419389d2022401c4181834e181a0b8c2c70f3905ae3c08686822f198c332870481cf1e9c171878c812b0e541ed40258aee0094360809500c62ddc48686c104021ada04ac0250e6a20a2012c025012a1ad205cc3f1085d025636b8831022e039c0128171012a234405c83930c4a05ac31c828903da22e447488e101160abc252846f001a06040c9817d109e08720c9c5f1032621920f6c02511a20e4c0b5863901ce10842558427094e14ec32687c312721a242f9827703da078c15a428982e2086e3128bf082d700d418140b9804a045c0b880950d6a1b7c1444095804a2b940b88625022e025405c88b900d623441b4869d0f8a26543ed411d8c4e180a05cc171022e039c0128421095610b421384a711a214ec1c6816b0f8624e410d85f30d12064c13b409582e2047408b8095071a234204ac117004a0aa427388b916e605c401a80e70d3e220410d8007012a02e405882c508ca14ec24784b0858b0d6414e8307078d0aa615489a102e2045c0738025081210842558427094e234429d8543071a05ac3e1832704361a2413b869f032205f40d38bdf080e17fa154c117004a2dcc0b8803501ce272c2168b770f1e0e3445c84e70436001c3068177012a180c34f80b90162082c14e8323154d086e0738025001a226c3e1821b0bee263c58c4289847a23420b8c0e7004a00e44498170848b1d0c3c84171804a039c01c828902e1060629188d882e30094073803903021afc122836902e108de0448ac68303009408b80e700721afc09b8133046e22e208bc8310302189408b418381aa05b418e4117804a039c0c180e7004a045c01c8289872e2b3208bc1810512192c4358525022d060e5f986be822f20a408b87f10fb6200c64a833703050a960bd81ca8513060401280e707090726286817703a506060c080250e99060641882890302) (ReplayFast.packedGroup 6 0x194c18e803f0de90336069833d047a1a9c24280cd0dba009413d88070d2e0344407865903fa14743b283168a3b09ec06686dd01a61a5c053851d0d6d03462f1866501a114761b4857b16d6194c40740d3867a08f435380cd004a09ec28e8807099a14a406988048a3b08f406686dd0b0e03342d280250212147419e86a7090a0b544ab833b0452288c22287048a3b211c266883e847b15dc06686dd021209ec18985870a3a233401286c90da2201c40284cd11661a5c40685d50d6e08f440546c9804a211c41f84cd11661a5c42f85d50d6e216411ec6b5047a04ec2f7c8f1173d15de0668109067a09ec0ff85ef0dba19640fe8577062d17be43186d1101d0d962f7830a83ff033436e88cc819b033441440cf8c7a2762066c109004a1b2437786cf18ce1b041b288630cc61e8c24a89e306d215ec61481ff019a033c559436582121b2463386c106c91bbe42386cf10851b2601285f9867a17de30586a681a328f432980d0888b14a4269816d11310d9635b85f911ea0d92068c0d1063910ce1148be111850d9622286b482130d9434c81091066097430586ef17e21b0449a88ad086612f63648a0903a5111635b8369027615ec0e981fd08890d962fb810986ca0424031831313b617945f886e50c5a1d0c32c436591a2200a084c8d110061aa4084860b08321bba084c3650d52209c373827b06261a6441581090c5a1a5c2ea882f0c061d0c32f842f174d0d964ed882d11a21aa413d85d30d2e200c413810983f20cf413d828b02121bbc20c8509097a33543d5899b05260afc16b80530fb622343c841098dca07e419e827b05160c4c305852902120c6425e836919aa1eac1b28aad133523461b8857b03fa276c2f2865917e1233e5ab8371185203cc24286c704f601fc34b85a50a521542466cb130c71230e2f38aae917b09b4374815d134e0f8245dc02b004e156a45cc29d11631a740d048af80d2019c1be82b2914b1fac16687ba8107189c041489b8c62020a31bc63711f52256287845508ba109404141c1838207d207ccc43195e0aca054c0f501f202a2424c2ef158a0acc66e8a63109213ba449c37511b507ae0f588249117127c34444f589ea1962228c15707bd0d9615e830902ba0f841ee8365046a00b4088810d0ba22a64228801e90cb0ca409982570c091c4e4f783288db31adc5bf86b482830de40a089028c4b022c51a8abf042e27bc3128445895a197a084c5090c161a6c08480511311042630581090a8a18d434c8b1512762fc466e844500711ae602f8c568d270d2c11486928c0f15d42b8c75915a22ada1b7c5610ace0dba21ec059000210f227ac3c5170a1a221d2cc650d4d0c8e2a58704862b0ccc19e83290fe1097634d89db062a0c8c5ae825d0ba620b212ec6a904b90c8e36c886516fa1b641d243158c0e1b6435a862d16fd07de61786b880e713342b8807309bd06761bc89c8828700640fb84c90a2a067422e83ed00ba0df406241198b121c4a07ec3790285034e18c836911bd01162b085470d4e08ac27a84cd09be03f419186970a5a04640228953062a034a441c54b13e5220636e8865935618e2130c26107790f2e1c583ca909f2c5401c446194d611821f5c3eb0071212625784ab0a7520f636189688fbf1b0c52d430b8dd22bac18580388fa30a0c4c2442b85ea1f42042c42b085a02123e8c08b11991ede28a8b0a8f4f15e4593478f8dd20d6c1ee83db02b61e0e139802c8eeb18bc45241318eea04c40034775809e04c4075476d8b5616b4240895e8ed7241433b8ade8e6b142c39a4151823605423adc2c304f20492208c67708211d0e302816b14cd1cee1ba82e88aeb15d41bc86b0860b057437483048e6b0bc40df4289884a0a2237ec1230d610c36179830c812f04dc04b43a5874a181a36dc15d05e20f82351c4a304821d62348cb51152e06f455046418cf21902326c6670b722252321c379136d19061bb86ae8c73029c35a462b8ada046c2d6436d85ea143c1b6451d874a2da405386b88513141c144414785ba051a0e4c6a100dd036e14f81c880cb038428e400d81b6003202ec05d001900ee01d800c8013002403240678012019a075c00901d503b600480ec800f001c0754097800e025a312c4210a1e13b2219c6db162610cc47a8a1688671b6c35a43a596d20e945c842ed85da1fc21ffc3ff08651856283892081fb03d407e8322837f022c0df4609835e0afc30a8a9c8c0f1b6435b4511871a0f7217cc94f171d058617c8511147e21d40b087830c0d05862888875085a28fc09d81608c0f2fb427283aa8bf72134534885284d31f8413487dc8bef009441941d184ae07422f8c60b129d12ce25988268b8b210426688488b5323fc419408d811a00322d0c6db167d16760ae86e907c5165e136839507c10f4634483d10d0916561368c068b231b3c3d8458d82ba14542e8405f80be00322c5c4411821029e2c580a68aef0da435b40a78b1a00e202dc4af027200e201ec0a7015200f402d4307806a0c1a2b4c39915c104ce197832902660eb229acb1d1136003228dc217065d14663f089fb0fe913ce5d3865a89c7177451d44e188560a26275828909cd0916122883089bb12ec5038243084a12ee3b588308967158c414449787160ca2246c38b0071115e3cf82cf0fd5112609d89a288871a242438656886b))))) (q (q (q (ReplayFast.packedGroup 6 0xcac29a888f03c60ff43b341f58d4221ac61185450393209441489e10ace063a0e0c0a70fb620cc04d83b10d4221ac41a8c230c161ac41c18829031f0d9c4dd82c6814f1ba4053418386d22882053c2fd031e07042618183014e0f440e084c30b1a057428a85cf0abe122c31781c883070bf40c181c10986057428a85cf0abe1634245835107ba0e2c01c87750393195c419882d105e1b0c4fc41c18a2a0d6c0c7815d01020bf42648b0b014e156c34e80610381063e0c7886683830a74061887318160cba0c7c2fd0afe160c0c18038830b0e24194824d07b1060e26488bc82db05b416687da81a71b840ae80d310b9029e28a815d0dd22e4c45e83dd02de029c627813b0b4505be2648b93117a2a820b6c0810f55058e0ae87b6822f1af401c410993622f7206bc6b50d6e2dac50c40d5988a2092068c217041e038406b846b0059033601980350e2604ca037c01700dd020e3f88109171d01be03781b7171e20cc31a8605034e1f6c5a6880280ff2e2c32b406f8c6a1b5c36c405797ae00e2006c00d005901564cf835a80a718f44a24049820604c2020c4990b5900fe2e18c2c805f0bf42ce400f801e152c2a486f0801f1a9c1a486670de100160668833005e003c19e8109019a001458686a705161a0450f807f00de0722017c00f067a04240668005161a1a9c0ea802f067600ee16a8802805f04240668005161a0cf43538485007e08a413d86f908661cac024400f821203340028b0d067a1a9c242803f045209ec40883710af630a40b680f30de21be43bb8769001e1a5c294802f03aa233a007c2290bce194c3354005821220c401d83b1007e05fc084833d04f61b0c3538229090a01042a7854b01e60cec037831911320aec3d5836902da09d411282c11086226c51a81fb0a1a015441b800f1032205c0b180051096063c2f9873907ea1d7421f40418d860cf43538485007e08a413d86f90e56010403f81d50866012634b8083005e00040b68317063a0dfc06a402f807e08a419e86a7090a1bc43a087050e6e1be4395827b031e1984101804901aa00bc09081fc80831b0c2d2806f01a1001611486610bce080c34b874109a2133c002403b8212014c60e823d00fe075401d8083067a042460e86a700fe0754242803f045209ec3ca884305b6015c20086f90e0a05bc39587370cc2060a01dc053047a149401d85e50212307403f81d5067a1a9c242803f045209ec4148791008227dc16d8401022e1be439b872b0307063c564818280830cf43c882db080205ba01dc10900a630745f8864b0a4a08f403f81d5067a1a9c242803f045209ec01d8c93051e0cec37c86f108661c7c3a08697087a01040b7403b8212014c60e833d0d4e15145f889990c9608f403f889b0a4a09d4242803f045205fc13d82ef03ea06e401d816f0f2e1e644fb81850bce1c1437a8697099e1e4c3bf884882df0cf43538485007e08a413d82db00ae1be43788a230ef21cac3a0818504062b2406a405585de0702029c1091062015402985a5067a1b0c353806f02de072619d80d082df1ba415d8c9303fe1eaa068c03f067a1a9c24282290b4a020c511406f807e1b0c114833d0d4e121419c81c905b230a419d877904d601ba02ac5a5007e0cf413d823d0d861a9c242822900aa0ce40e482d90676193c3bc40558d86042402a87870106226c3ca4083807e08a419e86a7090a05bc1914055807e1b0c114833d0d4e121413d82db00ae288c0b7870480a7175c2d2823d092a00fc084833d0d861a9c242822900a601543ca80d10a961de4382818b02dd015601f86c304520cf4353848504f60b6c02b8a231452149a029c083043500fe066810904f60cf44cd829300a600fc02a883084d714a451141ff84ea298c1f08157055e00e400e826a80ab308c58686c105160b6416d86c30f5630ec3cf8275111a1a1c44d863d0c62171442d890110c100fe13d833d0526266c353848501f601542f281ff007e1be43bc871f047a0b6c34b865314ca0c72037c10904f61a5c03786530af5089616c87ab0586147201fc27b067a0a4c112831d007e0cfc09083690d4e03ec4cd823d05b2255c16182db0f56016438c872501aa149445b84450a3b1f843eb8305192511163c888030c1609d4160c6e90db508f608488308443023401c41ff84f60cf414986a701f6266c08480410442089419f831d024214a406a87290e3a07fa110c04101f6121437c871f03ff016416d883080ab09ec19e82930d4e03ec242899b02122fc402a804103fe016416d82c105a60b5c42c87e910221ee43348221151a2262110c6f90e56151406585291446035442385a5022a266429f8abd03e2074c01c877f158907fe19e86a7090a033413d87190e3e1c9437c8669044a0cfc42d831d06fe14a406a405584f60cf414986a701f612144cd81090d2e07fc16d80550bb221620ffc27b0d2e2fc4325833d05261a9c07d84851336042414581ff10b21de416c87cb044a1eac57d831d10aa00fc2ef85dd0ded07fe19e86a701f6121413d86690df21bc438f8741087905be19e86a70a96121413d844502dd07f6110857a82df10cc34b40d1867a1a9c2a58117090a0cf413d80d1088a1a5a066c1ff0199034e2cb80a6819b042441880cd01a60cf411e86a7090a09ec16a89570d2e0a3c19d8693161205bc38287790bc2) (q (ReplayFast.packedGroup 6 0x1b140c7407987d220b203ac07505960ab2023c80906de2012020c2b5012e0ac2011cc8f10c1001e003802305fa143c0b74007800e0d441ad8333004601e4305850f0fb605b404082fd0d421a7414c80c3008203241e983c30d4e1adc61140418666143c04d84c51492011c01c804104da02cc1e984eb088e1a32023c6a116ca308c353404189ae1a8401c80d30196139c6118182800f01e4011850f09ae1f6c0b6808105fa026c3508041000e0a740538409084a108434e8095017602b427480d303de166c02340d38072167c065c6df0b2d025601480cb09d2031c0a9859f00721b7c13680948197102426b809b0d420224272813100721af429b8046814f0bf4003829d0082008c28780810d42032c27384eb0abe02b405380d30d3a2d7c2628455091218bc577836903a205f432b82551432307a053c3fd17fa1152003c04100560204458819902f205dc003829b008200a403c80230a1e135c3ed816d01020bf404d80c3014e0d8450c40c382a60224061400782f20664020802900f2008c28784d70fb605b4040809b0d42139c11b8b63110a10240038039065e1af402340c587120cb2023cc23008d02ae36f88f5022d029e0b48007065e167c2568cbb0cbe06aa020c0790046143c05380c50156010408181530b3e03d450a41038156008c28784eb008202ac0118079014e0314287808105fa02242cf8a15095202b4229829d03820bf414e8079004e08cc117813107b20cbc62740418156010401140ab804601e4062850f0fb605b404082fd0812109420e8421020606140ac802d09d202ac4518195053906163508c2309ae0bf404d869d008e13a404481850071040e17e859f09ca054c09d80c307b201843c140c585fa031450c83950392056401682650205072650c839505fa1b7c1ee41c18d3a068659e81a0818b143c27382370391029e011850f014e05640a9802d018a070427381c98842045a0e0c159005a0bf450c8265072a040e36f83da818b1a84611815300f2008c26b87db02da020417e809b0c5e18ec13980c507b6040c2cf803900820e240c1c409008d040e2108ccd00810316139862f02da008c30786a1184601e40a9850f0fb6020417e809b07920314020855f0b3e12b4065822f0cb6040c1948ae2820727ec41940cb81960a72062c63b0c5e135c2048421008e00e41058207039e0962053c0230a1e0bf4053841d0842111c06980c7019202240308039005a09940ca8c6f07b1029e011850f05fa1a8405386c11846139c2cb8a18814f008c28784e705fa157c0538a19072a2bba053c18315dd01e63508025184621bc17e80a7018a0d6c011850f0d42009461180790382040c06981c90072139c2af826d07b20da401286a11846266434e88208393143c2c784e68207008c28786a1004a308c05380c506b601e40e084d70fb605b404082fd0136002c0b4869d118a1014229810303e206aa0e0c0890b2613b20d5c6a118462f1457180431405040e1e58185097e00e203cc0250046135c3ed816d0102026c20484250d3a011c1e58078818b029c350802518460312069c05d1146030a062c02b0046143c17e86a110de131406283510796061403c8cdd08a612445de40c58046292426286a110de0094011850f09ae1f6c0b6808105fa026c06280c301a6114c204869d008d034e0148b75091212442a040c5898a1a8443780250a1e135c04d869d008e102422d80ad09d5011e5e28961008e0a0444389fb06f6010c09284a30003000452b40478ff21fdc1fd87a480870a0444389fb06f628bc4f581250946295c018804700861d0434b89c1063e088c32a40a78d42009461180230a1e1f6c040886f014e034c2048425018a02ac34e8bc512c213a415487f0818b054c0118421007209b420e86a110de056428782fd02060d6c016829d032a228c08580c48207008c21284090d4221bc05381590a1e1f6c04084c50206157c27480b3112a122424885ec8207009434e87f1178a27ec4b040d3804a308c43780a70a1e034c262845b01eb02cc27540d382b2143c17e835b0aba00b4069829d032a13ac0598b751146283422c40d38a1e032e05584ea814f054c03c80a719ba0102053c35101020bf41c485370652081c10a82110b7622e444780bb17fd01e61a8841d084200e41c485370652084444740418a1e139a011c16d0fb6029c012808105fa026c1d880cb01a6182c07585f702060da41ca839700721fc424a86a110d607e421b88e7034e2eec5d88b0500f206ac3ac875f0382008c07a804083832a540e485ac835706ac0d987b4820700942fb83330dbe182c350886b07ba04fc35d855f03c503ae36f802505fa0d44465838d0382040c1ed815304e603ac003805d1171078e2d688288393209c2b0882881a70bf406940cb814e1f6c17e80d3019507061a8851081971b0404088a70d3a032c338862f0db1032e2c888a90d82174c3b78b3f0e7d029e0e080a70fb605b404d83b1086e1a8443588331846032c0e48825105e26e40f189eb1052159c41e854f0a9a19cc5688a950c8d078e41286a1184621ac41486950ace23dc15184de83931a844358c2307620722065c6a110d6308c1d881e306660d6c1a8846d039215143f8828106f627ec18c855f019614f20f1c6a118460ec40fa88251052159c48e86b10fe20da41e58a0b1782) (ReplayFast.packedGroup 6 0xec463380250c16235c3f841cd809221443fe8a850f3906de56185808317286435983d6830b199c0224175900605c605586df025212f43a641298dba1adc36e812882cf1b4446b40d780922f4c3f481711021002600486dd01ae04a65b5863881af2354004c0091682035a078c1130251035e34e8049004a182c633820b0f89002600480250d3a1ad430587c50d821b7c10540098092002432b84ad03a604ec4f18c6701e1002632b86590156035c360800901da03c6012860b19cd03b64508a0b042a00e450c8174801302ac32b8659004a002435f8b6b01da0e741d08327064200e40b284ab08ce13bc2ab81291756044a076c0ab004a1a74305806e8013035c36080ab030a195c32c8025104e192c2af859b143216640b2821505ee0824078863b0d12155c243869d08ee00b41af800901da044a078c04908be14040c580f10f161e340b388d6831717e43f840f18bca059c1d2852f19be062c11580f10b56200425a877882cf151c0b3418b92ee337a0c2c049030a02ac63388110bca00942f88bc2830b195c22f817980920094413883f099a029c50d852a82eb11c4255816f914613ba0b0cb41111504862f9869d02dd00360068658810708541cc8cca80df0124033cc6718a90126024808280c70094413405182f20a1a024c61b0d320484024801700c601bc024c12100920144033882d0dc618b42178603030a1812033c1210bea019c031c063171d019e09086e310561eac02485f50fb61a6c4b187c500ce20543c880110c11048602888270c9601243ed83130242005c3d5816119ca1a64415869b0ba61f1466a8279168220cc20c84b303160d341a584e30d2e199c26a89530e161bb40ba83670409058634c8160830b073c2794161941601243ed882d024220ac34d87c504f2005c3d582bf19aa0a340b08315039e18b430241618242005c028882700920da41c6822f17f220cc20c88ab0263236c4124121926a200c028860b05f101ae0e78bf9065901260288827036e1a6c5c787ab13b63354098818510060bcc1c385a1179223f441981a7038e01ac0b0882502420734373801f102a01241aa88af153213ec576412180a2061440185a110662e3c0db87ab13b61a6c66a813105e62f240d3816103d607e4413829f0626182c20c812082c305841378791102a0b5c008862103b9061609881b7171e1a640f8883300a21eac16883b103fa1b8c1138bf106d22b0c24f8184826301445c781311006018c0fec60b135e20a2098c1b700a21b9409881fc836f014400b81b7126a182c17c8802836f1a6c3e281b700c5087e16a86d5129e153c2a68665044e1bcc0ce837704b9010e1b88b0f076e1c9c379821f0635000647182810002010a132c3710daa169c53d42638756019212ec2590ad621e212cc4390d5909561c08b1e84a72b4444340ab8dbe02ac5898a1881571b7c45f80aa84a319a432640b593d62f1a009c4130eb2004c05a423986d608e211ec6870b6a1a2211cc281066e26b45098317034e1592038c2f101f1014e13a805280db28bc038806d10f908de13c89ea81a318642fe85db0d861dac4cb85eb13f2049c489400d8cae085410780d10072119c3a8800c845f0e2424642258cce1bca111c5d30ed6193210ec5450925086e5508a96842309d42ce420b929e200a103c62b14aa244a04ac62b012906d62a38651008906ce4dd85ab0d4e19d4240834e81cf1564073412d83660dcc15340918982131c37481b506b62304096815b11e20242101c56312ed074617384c70982298c3c7416984ea225a067c6e9019d018e34c806282031f6c6728b4c80c70974419882d00c6200c0b481d102021f6a0e8c6e304ba20cc58084f10a26142440a882503f207ac4a5416984ba20ac031882702d215242a58833105a200c36387ab035a19a44a981a58aea15cc3ac416984ba20cc5ab880281bf0dd43ed40c98ade174c4c381ad096e2c84295841508c1019e28b8063003e0c2454c82bd02ba031c064813901be019c54f40b9834602e2087c659170a1a2a064c0c9179e173c45d810f0c01037e3718517057a057418480c701be05a4299813907c21a0c5c9416986120574371816904c5037e28b815d0612031c54c86e3006a13041318b930ba212b425780df021e0fcc5a1837c82fb00e426085850fcd019e0ae808b04da16741f081a5021a074412a817d00ce228a0ffc93b043a00e20e6c2510dce144c18681fd0c6604c6179838700920acc1588355026232dc2b481cc83fb0bcc1c3804905660ac41a9835502620cc4129898083f71b4c46b41f7935623d450c81f683eb2fd427741f18dae2ba2090c6b10d5a0d9c295852d0242127448941678d3a1f22083c10702cd07be47687590b65078e25782b5027623c20e7c253054905de0bb81cc83932064309884c8383109c4eb41ab8c8a131422e41998de21d120cac423097e116a0c7c6a30779050e32281428317062c13c82bf0519062661684c1098e114401c41858c5a1a1a024c2f311fa0e1c0248be483070cd44a9416f8ec61dca0b6c0370066074a060c155171203020b4c59500710566317870e822f1dfc55f410387322a4a07ac0370389034e49d8b810071032e11c87d28187061c1a5818881770d6429b40b399260a32056c6650cc6254a053c851107e305c2b08025108d025e106802c812b))) (q (ReplayFast.packedGroup 6 0x18bc144436b8c62043a1b2c56f13f50d8616487ea86bf08e454b421b97720e6410d434f8472139a1a6c23909d10cc62af8330867b091401c433b8b4a2b620c5c2e10f56062c3c84339813604b2001c00307ce14c20a4c14910110c3e0fc800d0519032e3e3856f019509a61cd813c8293214c1b887f480870ee41dd804317d61e7a021c6b10d5e238c08d82410ee2052c0a480430f1509862b08563108106e6130830e808306e402040498d5207cc3588049008e0b241344127824e2c9219ac1c700810cc610481c0807f089c179835b04e600fc1f1432d83f21972194c1fb0cad0c8e13a863106460c9e301844314561a22191c6311729064e2858ac303250c862858192861b142c550830d10fd0c561048c6d06290c7e5618a0b0cae08240fd81f9045e00e45e68708863b195c5cd81f90059064e55081928637206c2d543198c06021427443178172195a18ac2f306230824187c24303810c3628584e0812b158c2a380948613082432b42f9845e0caa17bca2715d90bb662182ec84df09bc1434233806e00d43138bcb023a0764344842904ee08cc49c85f2805700ac01382a285eb0d9c30340d38c4e034a179c227046e00b2176cb030071014e37480528597004416581de85bb03941228286845b130412185cc826708b4133813285b70c9401c42d981c204f216bc3810eb10b5631e86e904ea055c4a283de84a7094c05642d386b6131c3f342d18c4e0d920cdc1b7050e122c0cd42c7807211a41e2826f06610b0e2b181b28583238c43c40cd89e228fc04140518066014406642bf84ba081401c40e9838203a4146407780ee0f520dac6cf099a198c0da42bd800a1fc2158c1c70c090ab60048bf08557073401c425796a2095c1c942a98af21bf44de40458d9e0112025c54f00950a9631384f482831b1c0a0400d94160032151c5250ab50a6629284768527149423d428d8a82209a143c53f104d09ee645882684df223c413426b9932209a130c46f104d036606c882681cb0394413425d8b26209a122c583104d090e2bf8826847315f441342378aaa209a113c553104d08262398826840b163c41341fd88ca209a0fdc475104d07e6236882683ef123c345404b8da6012a0f8c2c3046d07ae3688b348353199c0d441098c5e04220a0c2d302810446088889c81e303c404140cd892e03320cec6cd033907a6365864082870bac0a141e7871e24f2038ca6300e10656317819483bb0b9c37d41d38c520ffa0c8c629032106fe28581be839b141c5cc41cb801220ca027c845009d07161f6858a838314ec41341bd8a7a209a01dc03b0f8906de2a1882680f7185c2098a7900f619dc33c872083570e6c159418b952e2a840de808b05ea0ad2053c2b105ce0bbc20540498092029a0c2c049082d05e602484dc82eb012425d4165809209120b0c04909ed05160248242825f0124586412d80920c42094c049061d044e02486ea81db012434f4083809221aa02fc0490a41016e0248522809f012442c402580921922007c093123d0026004812902ea016c0078067009200941d88c67104e20a44128079030a20aa025c1490b59003e0e981f702ea04a4025800f10ee0702025c049004a182c1d88c671862013c35f400f825205d41d881d3001e012c35580250aae166435f88a11416196432b800d0642119c076802d02ca017c089400f8092074c041806700b604a40ba83b118ce002402483b10eaa0094413812d001e213448b87cc825b1ef448b87e0801f009441386a90c9604bc35385470a9615243c287c90cd22c2413c800f0e0a1df4096412f868a1f12096c6110d2e04b426981b113fe26cc250867c81eb2c6c13040f1809209141b68ca48107012c57280831431019e0248830809f25340c5404b80962b0c0248175025203d4027885102ce1fd2027c049009e00944138009025205d402d804b0d7e157c07880f500ce0e4c09781fb0ff904be4bb81670f15019e02483b100cd03d609480250c1503c6024823b0762319c0788a1b0a8e21c43fa82390fc103c607a88d701e21fd43fb87f90f4a1f5433481af13663024250876c81eb01243fe839f0f7103c646b8c750fea1fdc3fc87a50faa1a9c3348667086e06bc1a486f3136630242508144809f2dac025c04900b6002450c86bf0096013c01c813701e20aac32440f1809605d41d880250cae2e9c01584870389013e024805b02ea0ec400484210956129c324865b0d1208b407a404b94321afc025804f186205d41d88657173604ba027ca190d7e05d41d8804f0d7e04a40ba802509de182c078412f894a03d2078c369011604bc0b387f08097012450c86bf06d21ad402d812902ea0ec4004867f0c92012c50580f10556022c097855905d904be02487b90f3a0b740e640f194321afc027c449074d012e024864914321afc1d880250556139c224850f02ca00e43058557096211c43bf804f00960e9c02484670762319c353833301e1016e0e98a0b1586016c4508a1914be06dc57283c70c19016e32b845f025205e40e5804903a62b0c505865702ea0ec4094802507e224a43178a07125a107c61883ef174e1c2435f8443113e121c0b0805b025e07a40f381ab0a3e01744ee41cb8252074c505800d1586195c0ba83b1004a02e43188aa50c1a072c47c83330c160e9205cc0b90c05074e09481750092) (q (ReplayFast.packedGroup 6 0xc2c07d86570c1e003401b84670a72096c40a87ab0fb63394165879081f700e4117826d079503de374850b02ba05f41368325079a0ccc5698ab481cb01bc07686e91495033e1d88313002e034205cc1570dd213242c485070b9d00c607680310c4e01bc16b80f70232033c12280e501720394122803501da03ec26482dd044e0bcc0db813300360ef40c884788267189c3a940cf8232189c067813305e605a40cb80388267033c0b580f70c4e090c0af40cf81f6189c26480cf05e61a241338271093e0fc42f740cf899204cc00d8191019d04ce4278bbb048606e40dd826e823303ec07b8627023209140728133017302e40db413382aa03941228627099214542e482f304620e6c09986888233189c08c8169007205ac179819784ce1a1c2e0868882d7189c01c80f702be189c127823c82d303ec07b86270982090c0af82f30d1208cc099c2350265057e05c81c08233132428a81d3019f0fc406740fb81f60e2c1cc40fb8dd2189c07d815b023103ee374862701f604663428687098e1e0a07dc6e9046e0d5411682da80a71ba40298bcd02d103de3138239127624dc06780e505ba05ac0cd40cf8c4e17bc163403180ce20cc3e2806f019e04bc0ef8119105a16944018825105e0d144a7866514de07a432184850062288c3a280fb01ee0a3c11f827d04fe18641234119905a01bc0ef80cf05ae03b426b812f0b4a200c23e8c27068a046440a86170d5a10440f480fd0ee1046611c85070d5e0dd43ed870302320d3c1a6815f039a1074179877f032e070a0efc0cf05ae01bc18a8ac30072077c40689490a8a0b720efc06f01da0b5c06781df0c9617942d28803004220920f1c569007209140aa808704d1077e00681db84720a1c0b5c2370639033e41682d706260ec4076806f02d6033c068c7ab01a220ba0b5c315045e0be2041c0830fa5048e11c831103822cb40fd847e813f186430b87a8810700143ff406f80ce20a4419809f00de020c08980ed0c4e1f140b5882f043e200a037c8330106027c3e283a700dd030e0f8875b0ae1020e041882880ef1f4403b40838762027c2fa841901da020c103814b1065020e076809f0186077c0d186270832076c41987c501da020c4178825107a159c47b8439023a048c4f441db927624dc11782c7006609740ed408383c6020a0d1c6270cb20c7c32b8763034617cc43b838283bf10640618c5a8297151c2b186ad06ce18ac52a894704b206ca061c09f083220cc076820704ea189c12f80c3002e052a0edc93b045e00e407281b7050e044448d414b82961efc53981d903bd052e0ec814a818709d4313868901860c7c0ed85f308822552103c083131a32920efc14b0f7e1ef43e78ac904a5052e00287d504ca1fea061c627064d027e0338833013e106407685e5029620a204fc83308320f5420583b10f8a20a441687f10f5618644fb80d1169e20bc1eb82070fb6339412a875b01862cec3ac8953056e1cb40ef8b33013e0532103c3b1053e081c1b543d790522d3c3d586190762020c0b2850309fe2b9c3ed8ce504aa1d6c0618759056e2d221eac067106620a407683d3083217940a5c7c5105a200c10589f7169e0d1410f81e9033a15343ac87790e3207ac114814b16a501be15e806e87a7005c16b436b870e0be217fc55f05d10be60068cb70cb2195c18e8329042a08241aa890885d300340db820905f10b5e15e87c484cb27dc332866305ae254a103c5630a8e23241b3820680df1f043e487bf0e1a09940374189847a13a201bc037031101fe561865700fe1c041b542d793c210e435686af0ad60b5a035cbe500d618344558be714be08bc38442258c620c6a0f6c669044900864a48485000a1b0c1748a6f0c8607a443c87590e361cf43a7872d0cd6008459a82290aa2053c0f684fd05fd0f2e37483ca84bf158c12f43d18abe06da0ccc00d065614dc11782bf023708240db40f58c22038c3338669014a046c1bc81d7033203d2052c6110ba61dac071822300620d243a280a50d4d0f2e6168189098e13621e4c6c3078f0f0c1e2c34115e90f0e36186690c22174c3b586670c9a28a457943c18d86069457b895280e701cc46d424d8ade0f02087c11317e2196432b816b0c5e1c042db810e82d719640b58687049a09da1dfc30906522b0c505833d04dd0d0e2a3894886370c9c5f8425f8a8e0c6a0c3c4cd0ade296c46e87a706ce251a02cc021030e097c1a18295077e09fc0a7871500b1049e27c84cd0786049c46d40b586f6049405a41518a0a00440a843c384962b4452d43bd899218bc27a41518de61c14397871d02a200f2125c4f9099a236c52d87a7081e092c4a340e38cf2038a123c96b12ca17ac123887a82bf08e428384c90b8e172414386e902bd0ede28384c90b8e17442278aa0874f2bec00b83a18fb61cec401430d8c6224944c5830c873f187440a439d8e0a0fdc37a439981ca0b7411882f282b31ba40ac4397845e00e40ab83dc872b05940038ca483c7292465240cd89e20594066887501160bc40f18a3685df0bbc215801d12810e3e53182ec81f3298c07c407380e6244a1c6c1fb036d0e0e244829880fb1c8c03e43818fb60b2440141db8cb22c540ed435d9052200c59787da84af0d7412b82be86bb2d4404581a706ba13ba1b9c0d5105a209438b881486df1b2c2ba80b48513) (ReplayFast.packedGroup 6 0x2fc40378273079218442e986690ed6209401b864d01de00b403bc1f90cad009e1b48a6306621ac2000c44b004e135c03b85a50126215442d87f70fc60004021c37b0502010c4fd40939066024c416404393d6238c021409380ee169401384d70b721fc41e480928133000c374827501221a2a049c7db0b520a040928ad880ef20ac419882d004e135c2e986110b7219a43b587f100ee00143f085190502010e0928770804f20ac419882d008604bc01387f107920d7c2e986110ed619a433388030f220cdc1b880f501fa051a021c82b008620b2043c0b90555010e021883280df000c0e88c2c8087009c3f883c9007f000c17386e9008600fc1db404380061ba41738bf1007e048a013c027178a01bc416882b1066000c33386690832135c3f88005079220240a48257066e010a037c82b1066009c5e287f1105a1064334806f000a0f242fd808580060b9c20c8329022e195c32c820902f6298c053402783aa009c416882b0c221064415882d106619a407a87ed000a2022013c0030762079c042812b04ea009c040812b0c1e026402782bf09de024c0434085810a20ca043c9cd0071021641587f1105a1064041c66900db0014414400180a60f242b987e30f5a0a041bd8b550002138c036407b8cd200143d88c830fc101de20c83c9109a158c011407181e62702037c41918121abc0d38369014d013e032841910b6212c027806b8a8e0b0a034c66900090196145800280bf0d4c4e3405980d60854062405386fe2bca028c20f05e500ee16e8311007100de2bc837f0d6100c627c80308007019c3e280030f5e0f4c01d403390d21fcc64d87ef00630aa403d4027883a108453180dc800b29cc56482228007019c001800511020b5a010c5471051001600280030f8a018c4018343105100160338005000603b41688021004e000c3e2800900c620b404e882f116609e43ed40058042000c3e2800900c62d04002402782e6000a010c0ab0005001600287f50ff61fcc2b081b4800720cc033800300660e843e2400390660ec416b8313004e00842fa8031006e019c3618145013a20942b788dd030e1e9c46d836715da18fc001891300ee21e201bc2d7006600c4010806f01da014c0d180670d861f1441787db1106030a019c027004200c40768033025e00dc0a2882503b204b441988db06d20bda01bc037006604bc010802701da00c403780511066019c2fa80d50f8a200c41288830ade061c17a80ac80a3189c47d84c90a2a0a940e98bdd010e0e6c1314037804e00cc097808300620af40654033804e03b40108627006201bc3748afb006600dc0ab839100a2017c16b805902220a8c26384910b9e048409c83aa80b3055c3748ab5030a04d429c405181da01bc01080270dd200cc01b839115f6006c31384c903220b5c0d182b100c900de3138bdd1702047401c8429040100ce374815d05e21654019803500e100ce3138434804f03b40378021006e021402c8051004e04b42c48627126e03ec54180330c0a189c0e783850be6100c44f886480a303b40378021006200dc04280590b122a0c0138627127624dc4c580e1011e315c034810d00520a6420185f30cae0142013c0ed00de008401b808500b2189c2c48a830fe224dc5cf80a1025a069c06d87db0126071c1598c5900d200a40138403033e17ca050c60511f6069c0f98b7d054e1f6a042c0ed0c4e24ec01c80d30c061f642348b15049e021405086270d12071409040a196fa1f1407686270d1207142f9817f00ce1c3405940858c4e142c0428188806f019c0378031004220cc3e280ed006e16240ab80330dd2189c49d82bd045e0b54067893703460a4c0508129072e0ccc5e684c70522087436186a68143024c1d582d880b300cc313893b064100de374862703fd00860338059006e00c403780ed0f8a20cc41685a50bca200c41287df0cda008202cc8330f8a20b407280a1006e04bc16b803100de169407b83a100b20ce407d40f7806600d4076863d0742024c1cd82b305720794203890b0be5039641687c500de03b40508037025e0b5c018880301ee0394096810101f7024c0d540e58b12039207bc5070c76132407d40e5811223aa050c8330f8a20b405080e5006e00c4037809f025e169407b88830ae605d43d5805910062054105834503d215d41818549176e21e42068bb2814320b40728037025e0b5c018806f0b4a03b42f2810302ea15cc3c88803102a082c0a0834503d2185c2a4875907821d5c3af81eb045212e414a80a107c9040e10d83a081cb1f14037850701da18ec2648037025e0b5c01880e5105a0464096801b08b6108420e80390206040608088028207040c08b4119899218ec283880301f7220c4a481e9034a15142a48953166a2f5c09f8aa10b91039641680ed00de00c401b80e501ef026c09785a500b3200c3d583450d4e15240f4857500b20f02072c63b09920b1421080568187030c056403790661f1401880e5006e0dca068c127015900de07282d7006201bc01b838b0b12033c07682d502ae1ba41d883130bca1b0c441882d01a2192c07d80f712e503ee0ba88150f561e4430b86a706961de42418481149903de1c581570dd2131c5e6800d07ba14e409440cf8b12055c374850b01121f9c2e5813d098e0414151403781ca0b5c03786c301ee20b400b86e9019e)))) (q (q (ReplayFast.packedGroup 6 0x104015849106b60a8c0d087a08083000c28380b908761cd400d82970dd2171c4958aa114c62a4c3c783fd022d00fe3dd82e30f3d00ce002803e8047002c00082bb0046009c3ed82cf0f21009e00183050422009c09d83af06b6131c45e402780060b4c108402384ea01bc005c00b004e01040028003083200044528a0f000e010c01187f100660b3403d87e28083000c013800b0832075434e8041000e04ac019882310c21ffc42987eb1082216c2098a730502174c2ff86970cd2199c0d881828067000c20c8869000e04ac04d8033109a212c3f08519106e20640e480e31372128c00940418002030c3c582cf0fa900ce00180650832008c5a788690762000404d8007006629cc4798ac90eb22a543a38b3305ca028c140837b067d00ce0008c9b0fe600cc3f786b1054226f2013c00b0762009c0028869083201041308547006e16ac430884110b612042e980448083106442587f5078a02ca013c83300061a74020841900022f1401380ad0fe2031417187b500d21eca013c82900821064005886900020aec5f88077004e07ec104800314c628c40ee8a9306f9009e001835b0762018c074802703820a742d7816d02ed010641488330006002c34e8419009e000415d8bf1012a07ec104800303ce010411081dc812b000c0208095051a070457e8a0903b902560f387c30432197a031c0650a8a157408283d10365013e03281d5053e21a41d8800101360b943a387490e961ccc3f88ac914e605344778b330eb21bcc479866910a9002e20c83b1000202ac0278063141e026c45280b1012a002a058c7b1059a1f82005c0050006018c0278001141e001c20c87f1106602142af800b17e1020e3d680830d5d002e18480c1001610c427780890425018e001804f0fe2000434e80c3016220cc2d480628187106422b80c30fc20b3c3cb40c394e62b2406282cf0fca030c3f140c5959229cc3cd879901872d3c12840b180061a745f888330006013c00384190fe202142af80c10006002c1848657086207e427384ef06b602c417d40c18cae07ec596816e810b27ec3ed40838ad606a2027c00301561fc41d880010106021434e8003009e0e4c1b4883300c72324414404f8832013c0568063006e0b8c3dd40858006020c3f8869d010902f610289d4810b02145f840ad8f620b8c3cb408380061fc434e80ad0256020a059c84d0786214a041c419105a20ac0418832815b079c4e980030b7a0772055c0cd072a000a031c4190f361e7c3cb8a7307850006001869d00022fc2029c00305ce0ad446384ef072221b2023c0030dd20bf4017815d04da09cc11683dd007204dc12280bf02c20184300400f97d207d2000c0091066018c0078009025e1fc432580010bea318402988030d4a126c1b88a7b0772128c1208946801f003c000817100c6192c02385f510661b0c047c8151066092c412400f82e2112c0b8800f0c9602ac000400f800600040b883b100c60b9c04786e903a22ac463b86570cb2086400788570425023e02380010bea329420c8833029620a2031c0c30002023c02386570cb22a9405980010186011c32b8aa503f2196418480ad011e018c1f587f1017a091406040c3800202b404780630fe208e418486570cb207e405e80c1850e15140b38802817b0ca405e802d191a083413d8038817b0ca406c821304d5018e031810e811f02b40008063008e2bec1d4808f016b18c418b408f8c62180c49b8b151316297c15f808f04f613a409e8c57050e02f42df81068167073c30640ad80c6112c00080570002018c32580ab8bea1fc43ed8833050202d204bc00306b60bf414e805d00c2025a02bc00305ce015c18480f880af000c173830914c607742d78c4305da2bf40e38039011a04e41c640478006011c00080ab00ae0ef407f405780061a740568bf08033000c264862f0a2a0c0400c82c51706065420f805700ba0302056c04709920004317868904e2106c32c40ab8002056402340a78c5e0c2a050c6e902ae09140c240478006011c04fc00901fd011e00180010c5e027c05080ad0d3a106405381f302262fc434381cb04b626fc2268046814f10643ff8c9b137d0286001809f0226000407f862f15f62e04343878104ed027e00180010c5e02ac0038395015a027c050869d014e20cc65587da815b292400040ab800618bc158860307e22f7420f808d03b9029e20c8841106e20e43ee83a30cd22b243338a7306f627ac37982c0814310643cf87970f1224743c9409f8ffe1e2c64d87d50fe625d450884090302136a000c005055a0002049c61511e10006001869d000101c6001815d05fa142c063406b806a090c59481bc8053000c37482e70052056c11b878f045a298a021c09f103a188c3da403780ca01aa002c69d000500064198043025e000442a8c730fee202c0498c530bd62c6c24287788003010c09780010ff2203465083370776024c0f68b0f07710006021812f0002184433485b90fe20f240028071006e088c401809386e2075a038c805106e0cdc1b880fd0675010e225882b1066024c000804300e21fe43f28365107501c602183c90fe1010e41680930002174c30886690ed602842d287f1008600dc32683410d4e01c43ed40a18c2201b6334806d0fe1010e02187dc804730640114093905620b441987f10002184433480051052) (q (ReplayFast.packedGroup 6 0xd240f682230dfe27443da8bc7002a0924357402b8076007400c8007025e00040158045106600be5e28007007e1a9c0208803105620b41a38379005d011600182eb16a228d404580fb012500fe40185490f5620ac4168669035a0f0201dc003003a00045f8800d077e089c17983590cf500a65f88333001a00a41df402d805a000201bc001003a2fc400681e30486046a019c3bd17e100c63d5861f105500b6001854517e20034019402b805a000a014c051065d0076003812f0002044c00e8bf1005220ca00ec833000e0064097802b003a001c1ae402f8692088a00ec00300020074016c62f005900760038bc5003a000c175800110d218945f8402b800e04bc015801e805b2f741cd811e8057001c018401d90061eac4158829105a06740d686690cce00b411140198056001c097801d003220cc0ea803b005e18c400388030fb60dd448a88db0abe00dc412403b80061a4457d8372803300740158007025e20cc001801902860754017c007100620ac3ed882d0aea19a416480a4803b20cc00e8007022604bc0008bf1005301fc017401d800e04bc00e8029106500ae0158001006a2fc201cc39f105500de2858318806b000c355800d05e600ce146803b03f202ea015c0070066007e5f8801b8002006c001800d0055006e000800d003e14dc19588e5075a06dc09b801a8067001c097883300632fc4013c001001a15a400f8026805f04ac6528803105620544148079105a19a43338411033a038c326802d87f2012a00dc1fb00360c72015c2170a360cb41ac4029800e0754401882b10521f6c16480f5105a27f448c8824803b001c21b81d506da03c431b801c804f0004006832b06d20e6c35880390abe046a00fc00300020ccc1ac83a517e21514187401d825e200c419882b10522094416856701ea1ac433383b306f20ddc0f785b0800f000c34e80030002005c07582fd06a2001c00f801d004e0574374802f064a0f741b4838b02fa00b40208832804f0ec45f880130832008e01f8832803b000c0008351194a03540ae86e900e20c94044817c800f000c000801705fa0d44003838702122fc402f89f111722bc40574017802e0002009c003000210641a8800d111220cc1b482ff0d61003e001835103310006001809f0001002e3d582e30f210006001869d0002004c007800b003a008c43880d7003202d45f84023800221c418680d6803b00040078013005204bc005811300920074000887101ae000415d80030c6224dc4c5805d00460d8c34387110539008e31886851276132a00ec00110e227f402440138006004c0078001003a283c003802302ba1ba400f88a50d860aec02680468047007400780010fe2004c05888a50d861f6c166892e803b002c002801d06462fc200ec00b000a000415d8bf1003a09d4318810b140d00760018631180a207c533865880371ae400140138006003c00082bb0026283c003801f00361ba40ae850b0065006e001869d000600040078013016210645078007003e002c15d88a50fe20ec42fa8395010a00dc2b6856b17e2020c32583090cae251c0fd81f9047600e40a98089017e0a6c04b86588027000c005863104ea004c00d86e905120074048868e8037002c00282750c6200c418d40138016003c00082bb004e000c002827501020892007c001001e002c57d8022801f000c34e88330016000415d8013001e2bec0228335003600d4026802a806b000c0538035072207743c7808d07fa107c44840458016000415d8013001e0424022804d801617d436187f1078a209440a80d1011d003e001838f085a16144b88053001e1dfc231878e802720cc001869d0016004c4348419076200ac01fc037105100ae02b8bf0802720cc0058013000210641d882bb005605e4056803100b600dc01f836917d2279c358403f80060bb42d788c7017a071c3bf40319492002a015c003146a26c45a8808b06d21ac42af8b70802718c445a827505dd002e005801307020002014c3611025004e00580130002008e40182df0f55004e0058023000600ac0ea80290016026c0a18005025620b40978833100620ac0f480d50ba61dac40a88250b4a190c009402b801600ac01440238002008c401402b800207540c58802805300a400280b68053000c005812f105a20cc036877a80470b843c8400b80060004011802b0052002c50788a5000e0dca005c0010056002c01f86c3005200143c882e30f6a1ecc1e387a480170a7c01480230136002c41986c3105a209440a856f0061002e014800b0056058c002800105762fc4026848b0cad0136001835b0546018432c8873053900a6001802b0046002c3748001057600a450788a5000e0574361801f008f00b42ce83e106b60da40fb84c712a21ac2016c00304da09cc02182f3008e19bc0b04029800200ac15d800b004601bc001804500521ba4136827300860bcc016818501420f3c01c81fd037a01ac02688b8808b000c0e886e902ba165402185cd044e0bcc1ad8273005d010e121833c80831b0c098402b801600ac157801d013100ae001827500161ba400082bb00aa0842011c00300161ba400082bb004600ac50780070a16057400f8033818e02240be826d07c60d6c0fb8ab48057000c011800b0dd2000415d81d10066001401580250d0900ae00187350036141c05c843b052e) (ReplayFast.packedGroup 4 0xec4194025807e20ca00fc001001a076c00f4021805619ea00fc00b001f20cc0978027003d002e225800100120ec400780230042000c353822b010e00241d88023000e05d401287910616002c419882b105a1eac40a81150ae60044054864c8047001c0b280228043000400783b1000e151401085470a92152c3c8800b106620ac3d586e9076e00dc40a403b8aea088a01bc669006d00265f88009002e07540038791025e200c419882b007620b201ec0070f2200844018829040620ca001c389042a000a01dc2e101e900de032815080072b2c00140339112000a017c065007900b6032818c80570d5c001402986a2000a003c0030d3a0ab4003401d81be200a00cc8030fb6224c412401585e60efa003c0051066001c0978019002a21c400e85a5000200a401586a717e20ccc006832b06d20c1c46d8193104900ae003809b0a96200c2a4882b0fb619a42ba86f912a60dd448a87310d5e053c0c74029800200b401486a6802b005400e8019006e20cc0018007025e0bac01585f5105619840df808e8057000c17581bf005d005600e8019000e04bc01d802b1066001c21b80330006001c438809b178a00fc01784d717e2192c00a880b0f6621543f18bd50aea09542b9837515822c8c383828500f9005600388710d4e08ac04d88030aea))) (q (ReplayFast.packedGroup 3 0x200c3ed801d003219a40eb836f14920a0c14288150cce00b41ce400d8006002e57d8001006a006a004cbf1000e000c0bc85f50002192c5cd80090016005441981871049002e1d880230025002600b8003000200a40068a0b00b1000e1568bf10c960024003800b028a000c04e88330d86003c3c8882b105a1eac41283b10cce0094064400f800e051400083130f2220cc4158079105a209425b80e3049a01ca001c001001a000c1df802105e5000e0078001001a001c00580090052000c1748be50066157c021836908321ac43ed87bb10c21e7c42081af00e9002e004800b025e007c01286a70456200c1a4882b105a) (q (ReplayFast.packedGroup 2 0x5c0058003800a02dc000c005055a112c5f88009000617d4003864b02f200340738001007a1e442d2883310561eac40181870cd22094524881515ee199c00881ed0e0a1d8438e8aff005e17a40f083b5161d0006006800300022e6c0048015021d003600380030c9600242fa81d515f6072c06b800d1056) (ReplayFast.packedGroup 1 0x338005000600c40004003800a0ab45f88007002e000c00081cb15f600245248038801304bc00c400797e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h42 h54 h58 h59 h61 h106 h119 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4090,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,Z1731,(R (R Z2619 u59 59) u179 179)⟩,⟨Z501,(R u57 Z1229 57),(R u54 (R u6 Z1921 6) 54),(R u120 Z2903 120)⟩,⟨(R u70 Z664 70),Z1415,Z2241,Z3372⟩,⟨Z847,Z1552,Z2411,Z3854⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4110,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),Z1777,Z2663⟩,⟨Z538,Z1328,(R u7 Z1977 7),Z3052⟩,⟨(R u7 Z700 7),Z1456,(R Z2273 u106 106),Z3425⟩,⟨(R Z894 u66 66),Z1576,Z2433,Z4032⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4131,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),Z1826,(R u120 Z2690 120)⟩,⟨Z575,Z1378,(R u120 Z2045 120),Z3264⟩,⟨Z745,(R u62 Z1491 62),(R (R Z2327 u105 105) u125 125),Z3524⟩,⟨Z933,Z1615,Z2475,Z4050⟩⟩,⟨⟨⟨Z459,Z4157,Z459,Z459⟩,(R (R Z1186 u8 8) u56 56),(R Z1875 u5 5),(R u62 (R u54 Z2758 54) 62)⟩,⟨Z618,Z1394,(R (R Z2194 u59 59) u171 171),Z3300⟩,⟨(R Z787 u72 72),(R Z1530 u126 126),Z2383,Z3690⟩,⟨(R Z977 u148 148),Z1638,(R u57 Z2505 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,Z1746,(R (R Z2644 u113 113) u123 123)⟩,⟨Z507,(R u57 Z1235 57),(R u70 Z1938 70),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩,⟨(R u70 Z673 70),Z1420,Z2255,Z3378⟩,⟨Z858,Z1562,Z2415,Z4017⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4115 u42 42) u106 106),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u54 (R u6 Z1076 6) 54),Z1784,Z2676⟩,⟨(R Z553 u140 140),(R (R Z1345 u59 59) u155 155),(R u71 Z1993 71),Z3211⟩,⟨(R u71 Z714 71),(R (R Z1476 u89 89) u125 125),Z2283,Z3445⟩,⟨Z902,Z1582,Z2450,Z4036⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4139,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),Z1836,Z2697⟩,⟨Z579,Z1382,(R u120 Z2054 120),Z3270⟩,⟨Z755,(R u62 Z1497 62),(R u62 Z2337 62),Z3582⟩,⟨Z942,Z1623,Z2483,Z4055⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1194,Z1883,(R u62 (R u54 Z2771 54) 62)⟩,⟨(R Z627 u69 69),Z1403,(R (R Z2219 u105 105) u123 123),(R u120 Z3310 120)⟩,⟨Z792,Z1534,Z2389,Z3746⟩,⟨Z983,(R u1 Z1655 1),(R u54 Z2560 54),Z4074⟩⟩⟩,⟨⟨⟨⟨Z161,Z4099,Z161,Z161⟩,Z1041,Z1752,Z2649⟩,⟨Z516,(R (R Z1293 u58 58) u154 154),(R u70 Z1949 70),(R u57 Z2926 57)⟩,⟨(R u70 Z679 70),Z1427,Z2259,Z3385⟩,⟨Z873,Z1566,Z2420,(R (R Z4021 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4120 u42 42) u106 106),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1091 70),(R Z1795 u67 67),(R u120 Z2680 120)⟩,⟨Z557,(R (R Z1370 u89 89) u123 123),(R Z2005 u119 119),(R (R (R Z3234 u59 59) u61 61) u191 191)⟩,⟨(R u71 Z723 71),(R (R Z1480 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3472⟩,⟨Z913,Z1587,(R Z2460 u176 176),Z4040⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4144,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1144 71),Z1844,(R u54 Z2706 54)⟩,⟨Z599,Z1386,(R u57 Z2080 57),(R u62 Z3277 62)⟩,⟨(R Z763 u8 8),Z1508,(R Z2351 u42 42),Z3610⟩,⟨(R Z949 u67 67),Z1628,Z2487,Z4060⟩⟩,⟨⟨Z480,(R u120 Z1202 120),Z1890,Z2819⟩,⟨(R u6 Z641 6),Z1407,Z2223,Z3319⟩,⟨(R u1 Z804 1),Z1538,Z2395,Z3757⟩,⟨Z995,(R u65 Z1679 65),(R u122 Z2587 122),(R (R Z4079 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4105,Z187,Z187⟩,(R Z1051 u69 69),(R Z1768 u3 3),Z2656⟩,⟨(R Z526 u67 67),(R u122 Z1314 122),(R u7 Z1967 7),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u7 Z691 7),(R (R Z1451 u61 61) u157 157),Z2269,Z3412⟩,⟨Z880,Z1571,Z2425,Z4025⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4125,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1105 u118 118),(R Z1820 u164 164),(R u120 Z2684 120)⟩,⟨Z563,(R (R Z1374 u89 89) u123 123),(R (R Z2035 u8 8) u56 56),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z730 71),Z1486,Z2317,Z3495⟩,⟨Z926,(R Z1609 u160 160),Z2471,Z4045⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4150,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R Z1158 u119 119),Z1849,(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125)⟩,⟨Z610,Z1390,Z2181,Z3296⟩,⟨Z777,Z1513,(R (R Z2378 u106 106) u126 126),Z3633⟩,⟨Z953,Z1634,(R u57 Z2497 57),Z4065⟩⟩,⟨⟨Z493,(R u57 Z1220 57),(R Z1901 u69 69),Z2824⟩,⟨(R u6 Z650 6),Z1411,Z2231,Z3325⟩,⟨(R u65 Z824 65),Z1544,Z2401,Z3817⟩,⟨Z1002,(R (R Z1715 u2 2) u42 42),Z2613,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4091 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1027 u5 5),(R (R Z1741 u66 66) u106 106),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨Z503,(R u57 Z1231 57),(R u54 (R u6 Z1924 6) 54),(R u120 Z2904 120)⟩,⟨(R u70 Z667 70),Z1417,Z2242,Z3373⟩,⟨Z849,Z1553,Z2412,Z3866⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4112,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),Z1778,Z2667⟩,⟨(R Z550 u140 140),Z1334,(R u7 Z1978 7),(R Z3103 u123 123)⟩,⟨(R u7 Z703 7),Z1457,(R Z2275 u106 106),Z3427⟩,⟨(R Z896 u66 66),Z1578,Z2434,Z4033⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4132,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1832,(R u120 Z2691 120)⟩,⟨Z576,Z1379,Z2048,(R u62 Z3265 62)⟩,⟨Z746,Z1492,(R (R Z2328 u105 105) u125 125),Z3545⟩,⟨Z935,Z1616,Z2476,Z4051⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4159,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R (R Z1187 u8 8) u56 56),Z1879,(R u62 (R u54 Z2761 54) 62)⟩,⟨Z619,Z1395,(R (R Z2195 u59 59) u171 171),(R u120 Z3307 120)⟩,⟨(R Z789 u72 72),(R Z1531 u126 126),Z2385,Z3694⟩,⟨Z978,Z1639,(R u57 Z2506 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4095,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,Z1748,(R (R Z2645 u119 119) u123 123)⟩,⟨Z510,Z1269,(R u70 Z1940 70),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩,⟨(R u70 Z674 70),Z1421,Z2256,Z3380⟩,⟨Z860,Z1563,Z2416,Z4018⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4116 u42 42) u106 106),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1077 6) 54),Z1786,Z2677⟩,⟨Z554,(R (R Z1346 u59 59) u155 155),(R u71 Z1997 71),Z3231⟩,⟨(R u71 Z717 71),(R (R Z1477 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),Z3446⟩,⟨Z903,Z1583,(R Z2456 u176 176),(R (R Z4037 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4140,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1838,Z2700⟩,⟨Z580,Z1383,(R Z2059 u72 72),Z3271⟩,⟨Z758,(R u62 Z1499 62),(R u62 Z2339 62),Z3586⟩,⟨(R Z945 u67 67),Z1625,Z2484,Z4056⟩⟩,⟨⟨Z474,(R u120 Z1196 120),Z1884,(R (R u54 Z2776 54) u56 56)⟩,⟨(R Z628 u69 69),Z1404,(R (R Z2220 u105 105) u123 123),(R Z3313 u126 126)⟩,⟨(R u1 Z795 1),Z1535,Z2390,Z3749⟩,⟨Z984,(R u1 Z1656 1),(R (R Z2565 u58 58) u178 178),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4101,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1043,Z1754,Z2650⟩,⟨Z519,(R (R Z1294 u58 58) u154 154),(R Z1952 u118 118),(R u57 Z2927 57)⟩,⟨Z682,Z1428,Z2266,Z3386⟩,⟨Z875,Z1567,Z2421,Z4022⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4122 u42 42) u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),(R Z1797 u67 67),Z2681⟩,⟨Z558,(R (R Z1371 u89 89) u123 123),Z2011,Z3247⟩,⟨(R u71 Z726 71),Z1481,Z2304,Z3473⟩,⟨Z916,Z1593,(R Z2461 u176 176),Z4041⟩⟩,⟨⟨⟨Z421,Z4146,Z421,Z421⟩,(R u71 Z1148 71),Z1846,(R u54 Z2707 54)⟩,⟨(R Z601 u5 5),Z1387,(R u57 Z2081 57),(R u62 Z3280 62)⟩,⟨Z771,Z1509,Z2357,Z3611⟩,⟨(R Z950 u67 67),Z1629,(R u57 Z2490 57),Z4062⟩⟩,⟨⟨Z481,(R u120 Z1204 120),Z1892,Z2820⟩,⟨(R u6 Z642 6),Z1408,Z2228,Z3320⟩,⟨(R u1 Z806 1),Z1539,Z2396,Z3793⟩,⟨Z998,(R (R Z1687 u105 105) u113 113),(R (R Z2590 u113 113) u118 118),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4106,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),Z1773,Z2657⟩,⟨Z527,(R u122 Z1315 122),(R u7 Z1968 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u7 Z694 7),(R (R Z1452 u61 61) u157 157),(R Z2270 u106 106),Z3413⟩,⟨Z882,Z1572,Z2427,Z4026⟩⟩,⟨⟨⟨Z368,Z4126,Z368,Z368⟩,Z1110,(R Z1823 u164 164),(R u120 Z2685 120)⟩,⟨Z564,Z1375,Z2038,(R (R Z3261 u119 119) u125 125)⟩,⟨(R u71 Z732 71),Z1487,(R (R Z2323 u105 105) u125 125),Z3505⟩,⟨Z928,(R Z1610 u160 160),Z2472,Z4047⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),Z4152,(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,Z1163,Z1850,(R (R (R Z2750 u118 118) u119 119) u125 125)⟩,⟨Z612,Z1391,Z2185,Z3297⟩,⟨Z781,Z1518,(R (R Z2380 u106 106) u126 126),Z3645⟩,⟨(R Z973 u148 148),Z1635,(R u57 Z2499 57),(R (R Z4066 u42 42) u106 106)⟩⟩,⟨⟨(R Z495 u3 3),(R u57 Z1223 57),(R Z1904 u69 69),(R Z2829 u56 56)⟩,⟨(R u6 Z651 6),Z1412,Z2232,Z3328⟩,⟨(R u65 Z830 65),Z1547,Z2404,Z3823⟩,⟨Z1003,(R (R Z1718 u2 2) u42 42),(R (R Z2615 u59 59) u179 179),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4092,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1028 u5 5),(R (R Z1744 u66 66) u106 106),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨Z504,(R u57 Z1232 57),(R u54 (R u6 Z1925 6) 54),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩,⟨(R u70 Z668 70),Z1418,Z2243,Z3375⟩,⟨Z854,Z1555,Z2413,Z3868⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4113 u42 42) u106 106),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u54 (R u6 Z1067 6) 54),Z1780,(R Z2670 u56 56)⟩,⟨(R Z551 u140 140),Z1339,(R u71 Z1988 71),(R u62 (R u54 Z3178 54) 62)⟩,⟨(R u7 Z704 7),Z1462,Z2276,Z3441⟩,⟨(R Z897 u66 66),Z1579,Z2435,Z4034⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4133,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1833,(R u120 Z2692 120)⟩,⟨Z577,Z1380,(R u120 Z2049 120),(R u62 Z3267 62)⟩,⟨Z749,(R u62 Z1494 62),Z2329,Z3550⟩,⟨Z937,Z1618,Z2479,(R (R Z4052 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z4161,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,Z1191,Z1880,(R u62 (R u54 Z2762 54) 62)⟩,⟨Z622,Z1396,Z2214,(R u120 Z3308 120)⟩,⟨(R Z790 u72 72),(R Z1532 u126 126),Z2387,Z3696⟩,⟨Z979,(R u1 Z1644 1),Z2541,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4096,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1037,Z1749,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨Z512,(R (R Z1291 u58 58) u154 154),(R u70 Z1944 70),(R u120 (R Z2910 u119 119) 120)⟩,⟨(R u70 Z676 70),Z1423,Z2257,Z3382⟩,⟨(R Z866 u2 2),Z1564,Z2418,Z4019⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4117 u42 42) u106 106),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1086 70),Z1789,(R u120 Z2678 120)⟩,⟨Z555,(R (R Z1347 u59 59) u155 155),(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u191 191)⟩,⟨(R u71 Z720 71),(R Z1478 u125 125),(R (R Z2299 u61 61) u173 173),Z3469⟩,⟨Z905,Z1585,(R Z2458 u176 176),Z4038⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4141,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),Z1839,(R u54 Z2701 54)⟩,⟨Z590,Z1384,(R u57 Z2076 57),Z3274⟩,⟨(R Z760 u8 8),(R u62 Z1500 62),(R u62 Z2343 62),Z3602⟩,⟨(R Z947 u67 67),Z1626,Z2485,Z4057⟩⟩,⟨⟨Z477,(R u120 Z1198 120),Z1886,Z2817⟩,⟨(R Z632 u69 69),Z1405,(R Z2221 u123 123),Z3317⟩,⟨(R u1 Z798 1),Z1536,Z2392,Z3754⟩,⟨Z988,(R u65 Z1670 65),(R u122 Z2581 122),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4102 u42 42) u106 106),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1045,Z1760,Z2651⟩,⟨(R Z521 u67 67),(R (R Z1295 u58 58) u154 154),Z1958,(R u57 Z2928 57)⟩,⟨Z686,Z1434,Z2267,Z3388⟩,⟨Z876,Z1569,Z2422,Z4023⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4123,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R Z1798 u67 67),Z2682⟩,⟨Z559,(R (R Z1372 u89 89) u123 123),Z2022,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u71 Z727 71),Z1482,Z2306,Z3489⟩,⟨(R Z919 u3 3),Z1595,Z2469,Z4042⟩⟩,⟨⟨⟨Z424,Z4147,Z424,Z424⟩,(R u71 Z1150 71),Z1847,Z2713⟩,⟨(R Z602 u5 5),Z1388,(R u57 Z2083 57),Z3283⟩,⟨Z772,Z1510,Z2359,Z3613⟩,⟨Z951,Z1631,(R u57 Z2493 57),Z4063⟩⟩,⟨⟨Z484,(R u120 Z1207 120),Z1895,Z2821⟩,⟨(R u6 Z647 6),Z1409,Z2229,Z3321⟩,⟨(R Z814 u145 145),Z1541,Z2398,Z3811⟩,⟨Z999,Z1693,Z2594,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4107,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),Z1774,Z2661⟩,⟨Z529,(R Z1316 u89 89),(R u7 Z1974 7),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u7 Z695 7),(R (R Z1453 u61 61) u157 157),(R Z2271 u106 106),Z3415⟩,⟨Z884,Z1573,Z2430,Z4029⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4127,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),(R Z1824 u164 164),(R u120 Z2686 120)⟩,⟨Z566,Z1376,Z2042,(R (R Z3262 u119 119) u123 123)⟩,⟨Z735,(R u62 Z1488 62),(R Z2324 u105 105),Z3517⟩,⟨Z929,(R Z1612 u160 160),Z2473,Z4048⟩⟩,⟨⟨⟨Z450,Z4153,Z450,Z450⟩,Z1168,Z1851,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨Z613,Z1392,(R (R Z2191 u59 59) u171 171),(R u120 Z3298 120)⟩,⟨Z784,Z1519,(R (R Z2381 u106 106) u126 126),Z3663⟩,⟨(R Z975 u148 148),Z1636,(R u57 Z2502 57),Z4067⟩⟩,⟨⟨(R Z496 u3 3),(R u57 Z1225 57),Z1905,(R Z2830 u56 56)⟩,⟨(R u6 Z653 6),Z1413,Z2233,Z3351⟩,⟨(R (R Z840 u89 89) u113 113),Z1549,Z2409,Z3824⟩,⟨Z1004,Z1720,(R (R Z2616 u59 59) u179 179),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R (R Z1745 u66 66) u106 106),(R (R Z2643 u113 113) u119 119)⟩,⟨Z506,(R u57 Z1234 57),(R u70 Z1935 70),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩,⟨(R u70 Z670 70),Z1419,Z2254,Z3376⟩,⟨Z856,Z1561,Z2414,Z4015⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4114 u42 42) u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u54 (R u6 Z1073 6) 54),Z1783,(R u120 Z2674 120)⟩,⟨(R Z552 u140 140),(R (R Z1344 u59 59) u155 155),(R u71 Z1991 71),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u190 190)⟩,⟨(R u7 Z706 7),Z1468,Z2280,Z3443⟩,⟨Z898,Z1581,Z2439,Z4035⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4137,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1835,Z2693⟩,⟨Z578,Z1381,(R u120 Z2051 120),(R u62 Z3268 62)⟩,⟨Z751,(R u62 Z1496 62),(R u62 Z2332 62),Z3581⟩,⟨Z939,Z1621,Z2482,Z4053⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4166,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u120 Z1193 120),Z1881,(R u62 (R u54 Z2770 54) 62)⟩,⟨Z625,Z1402,(R (R Z2217 u105 105) u123 123),Z3309⟩,⟨(R Z791 u72 72),(R Z1533 u126 126),Z2388,Z3743⟩,⟨Z982,(R u1 Z1653 1),(R u54 Z2548 54),Z4072⟩⟩⟩,⟨⟨⟨⟨Z141,Z4097,Z141,Z141⟩,Z1039,Z1751,Z2647⟩,⟨Z513,(R (R Z1292 u58 58) u154 154),(R u70 Z1946 70),(R u120 (R Z2911 u118 118) 120)⟩,⟨(R u70 Z677 70),Z1425,Z2258,Z3384⟩,⟨(R Z868 u2 2),Z1565,Z2419,Z4020⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4118 u42 42) u106 106),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),(R Z1794 u67 67),(R u120 Z2679 120)⟩,⟨Z556,Z1365,(R u71 Z2002 71),(R (R (R Z3233 u59 59) u61 61) u191 191)⟩,⟨(R u71 Z721 71),(R (R Z1479 u89 89) u125 125),(R (R Z2300 u61 61) u173 173),Z3470⟩,⟨Z907,Z1586,(R Z2459 u176 176),Z4039⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4142,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),Z1842,(R u54 Z2704 54)⟩,⟨Z596,Z1385,(R u57 Z2078 57),(R u62 Z3276 62)⟩,⟨(R Z761 u8 8),Z1502,(R u62 Z2345 62),Z3606⟩,⟨(R Z948 u67 67),Z1627,Z2486,Z4058⟩⟩,⟨⟨Z478,Z1200,Z1889,Z2818⟩,⟨Z633,Z1406,(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨(R u1 Z802 1),Z1537,Z2394,Z3756⟩,⟨Z992,(R u65 Z1673 65),(R u122 Z2582 122),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4103,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1048,Z1763,Z2655⟩,⟨(R Z522 u67 67),Z1312,(R u7 Z1965 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u7 Z688 7),(R (R Z1450 u61 61) u157 157),Z2268,Z3390⟩,⟨Z878,Z1570,Z2424,Z4024⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4124,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1799,Z2683⟩,⟨Z560,(R Z1373 u123 123),(R (R Z2034 u8 8) u56 56),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u71 Z729 71),(R u62 Z1485 62),Z2311,Z3491⟩,⟨Z925,Z1601,Z2470,Z4043⟩⟩,⟨⟨⟨Z433,Z4148,Z433,Z433⟩,(R u71 Z1153 71),Z1848,(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125)⟩,⟨Z609,Z1389,Z2170,(R u120 Z3295 120)⟩,⟨Z775,Z1512,(R (R Z2376 u106 106) u126 126),Z3632⟩,⟨Z952,Z1633,(R u57 Z2496 57),Z4064⟩⟩,⟨⟨Z490,(R Z1210 u72 72),(R Z1900 u69 69),Z2823⟩,⟨(R u6 Z648 6),Z1410,Z2230,Z3323⟩,⟨(R u65 Z821 65),Z1543,Z2399,Z3816⟩,⟨Z1001,Z1696,Z2607,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4108,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1060 6),Z1775,Z2662⟩,⟨Z532,Z1322,(R u7 Z1976 7),(R (R u122 (R Z2998 u106 106) 122) u126 126)⟩,⟨(R u7 Z697 7),(R (R Z1454 u61 61) u157 157),(R Z2272 u106 106),Z3417⟩,⟨(R Z892 u66 66),Z1575,Z2432,Z4031⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4129,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R Z1825 u164 164),Z2689⟩,⟨Z574,Z1377,(R u120 Z2043 120),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z739,(R u62 Z1490 62),(R (R Z2325 u105 105) u125 125),Z3522⟩,⟨Z931,(R Z1613 u160 160),Z2474,Z4049⟩⟩,⟨⟨⟨Z453,Z4155,Z453,Z453⟩,Z1174,Z1852,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨Z616,Z1393,(R (R Z2193 u59 59) u171 171),(R u120 Z3299 120)⟩,⟨(R Z786 u72 72),(R Z1529 u126 126),Z2382,Z3689⟩,⟨(R Z976 u148 148),Z1637,(R u57 Z2503 57),Z4068⟩⟩,⟨⟨(R Z500 u3 3),(R u57 Z1226 57),(R u6 Z1918 6),(R u120 Z2902 120)⟩,⟨(R u70 Z661 70),Z1414,Z2240,Z3352⟩,⟨Z845,Z1550,Z2410,Z3825⟩,⟨Z1019,Z1722,(R (R Z2618 u59 59) u179 179),Z4089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
